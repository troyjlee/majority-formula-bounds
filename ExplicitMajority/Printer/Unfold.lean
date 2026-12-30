import ExplicitMajority.Printer.Program

/-!
# Unfolding a shared circuit on a fixed binary stack machine

A record consists of instructions 00 and 01 for emitting a bit, 10 followed by a
unary displacement for a forward call, and 11 for return. On a call the machine saves
a marker, traverses the displacement, runs the child, and restores the program tape.
The output stack receives bits in reverse chronological order.
-/

namespace ExplicitMajority.Printer.Unfold

open Turing TM2.Stmt

inductive Stack | tape | trail | counter | result
  deriving DecidableEq

inductive PC | run | count | skip | bypass | restore | clear
  deriving DecidableEq

open Stack PC

instance : Fintype Stack := ⟨{tape, trail, counter, result}, by intro k; cases k <;> simp⟩
instance : Fintype PC := ⟨{run, count, skip, bypass, restore, clear}, by intro l; cases l <;> simp⟩

abbrev Stmt := BitStmt Stack PC (Option Bool)
abbrev Cfg := BitCfg Stack PC (Option Bool)

def jumpTo (l : PC) : Stmt := load (fun _ => none) (goto (fun _ => l))

/-- Every ordinary bit on the history stack is topped by zero. A bare one is a marker. -/
def move (q : Stmt) : Stmt :=
  pop tape (fun _ b => b) (push trail (·.getD false) (push trail (fun _ => false) q))

def code : PC → Stmt
  | run => move (branch (·.getD false)
      (move (branch (·.getD false) (jumpTo restore) (jumpTo count)))
      (move (push result (·.getD false) (jumpTo run))))
  | count => move (branch (·.getD false)
      (push counter (fun _ => true) (jumpTo count))
      (push trail (fun _ => true) (jumpTo skip)))
  | skip => pop counter (fun _ b => b) (branch Option.isSome
      (move (branch (·.getD false)
        (move (branch (·.getD false) (jumpTo skip) (jumpTo bypass)))
        (move (jumpTo skip)))) (jumpTo run))
  | bypass => move (branch (·.getD false) (jumpTo bypass) (jumpTo skip))
  | restore => pop trail (fun _ b => b) (branch Option.isSome
      (branch (·.getD false) (jumpTo run)
        (pop trail (fun _ b => b) (push tape (·.getD false) (jumpTo restore))))
      (jumpTo clear))
  | clear => pop tape (fun _ b => b) (branch Option.isSome (jumpTo clear) halt)

def machine : Program Stack where
  Label := PC
  State := Option Bool
  main := run
  init := none
  code := code

def bank (x h c o : List Bool) : Stack → List Bool
  | tape => x
  | trail => h
  | counter => c
  | result => o

def cfg (l : PC) (x h c o : List Bool) : Cfg := ⟨some l, none, bank x h c o⟩

abbrev Exec := Runs (TM2.step code)

private theorem tape_update (x h c o y : List Bool) :
    Function.update (bank x h c o) tape y = bank y h c o := by
  funext k; cases k <;> rfl

private theorem trail_update (x h c o y : List Bool) :
    Function.update (bank x h c o) trail y = bank x y c o := by
  funext k; cases k <;> rfl

private theorem counter_update (x h c o y : List Bool) :
    Function.update (bank x h c o) counter y = bank x h y o := by
  funext k; cases k <;> rfl

private theorem result_update (x h c o y : List Bool) :
    Function.update (bank x h c o) result y = bank x h c y := by
  funext k; cases k <;> rfl

private theorem bank_tape (x h c o : List Bool) : bank x h c o tape = x := rfl
private theorem bank_trail (x h c o : List Bool) : bank x h c o trail = h := rfl
private theorem bank_counter (x h c o : List Bool) : bank x h c o counter = c := rfl
private theorem bank_result (x h c o : List Bool) : bank x h c o result = o := rfl

local macro "transition" : tactic => `(tactic|
  (apply Runs.one
   simp [cfg, TM2.step, TM2.stepAux, code, move, jumpTo, tape_update, trail_update,
     counter_update, result_update, bank_tape, bank_trail, bank_counter, bank_result]))

def save : List Bool → List Bool → List Bool
  | [], h => h
  | b :: x, h => save x (false :: b :: h)

theorem save_append (a b h : List Bool) : save (a ++ b) h = save b (save a h) := by
  induction a generalizing h <;> simp_all [save]

theorem rewind (a x h o : List Bool) :
    Exec (cfg restore x (save a h) [] o) (cfg restore (a ++ x) h [] o) a.length := by
  induction a generalizing h with
  | nil => exact Runs.refl _ _
  | cons b a ih =>
    have step : Exec (cfg restore (a ++ x) (false :: b :: h) [] o)
        (cfg restore (b :: (a ++ x)) h [] o) 1 := by transition
    exact (ih (false :: b :: h)).trans step

theorem loadCount (k : ℕ) (x h c o : List Bool) :
    Exec (cfg count (List.replicate k true ++ false :: x) h c o)
      (cfg skip x (true :: save (List.replicate k true ++ [false]) h)
        (List.replicate k true ++ c) o) (k + 1) := by
  induction k generalizing h c with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, save]
    transition
  | succ k ih =>
    have step : Exec (cfg count (true :: (List.replicate k true ++ false :: x)) h c o)
        (cfg count (List.replicate k true ++ false :: x) (false :: true :: h)
          (true :: c) o) 1 := by transition
    have e := step.trans (ih (false :: true :: h) (true :: c))
    rw [List.replicate_succ, List.cons_append, List.cons_append, save, List.cons_append]
    have heq : List.replicate k true ++ true :: c = true :: (List.replicate k true ++ c) := by
      calc
        _ = (List.replicate k true ++ [true]) ++ c := by simp
        _ = _ := by rw [← List.replicate_succ', List.replicate_succ, List.cons_append]
    rw [heq, Nat.add_comm 1] at e
    exact e

def jump (k : ℕ) : List Bool := true :: false :: (List.replicate k true ++ [false])

@[simp] theorem length_jump (k : ℕ) : (jump k).length = k + 3 := by simp [jump, Nat.add_assoc]

/-- Displacements count instructions, not bits. Thus a long address in an intervening
instruction contributes just one to the displacement. -/
inductive Span : ℕ → List Bool → Prop
  | nil : Span 0 []
  | emit {k a} (b : Bool) : Span k a → Span (k + 1) (false :: b :: a)
  | ret {k a} : Span k a → Span (k + 1) (true :: true :: a)
  | addr {k a} (j : ℕ) : Span k a → Span (k + 1) (jump j ++ a)

theorem Span.append {k l a b} (ha : Span k a) (hb : Span l b) : Span (k+l) (a++b) := by
  induction ha with
  | nil => simpa
  | emit d _ ih => rw [Nat.succ_add]; exact .emit d ih
  | ret _ ih => rw [Nat.succ_add]; exact .ret ih
  | addr j _ ih => rw [Nat.succ_add, List.append_assoc]; exact .addr j ih

theorem Span.le {k a} (ha : Span k a) : k ≤ a.length := by
  induction ha <;> simp <;> omega

theorem bypassAddr (k : ℕ) (x h c o : List Bool) :
    Exec (cfg bypass (List.replicate k true ++ false :: x) h c o)
      (cfg skip x (save (List.replicate k true ++ [false]) h) c o) (k + 1) := by
  induction k generalizing h with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, save]
    transition
  | succ k ih =>
    have step : Exec (cfg bypass (true :: (List.replicate k true ++ false :: x)) h c o)
        (cfg bypass (List.replicate k true ++ false :: x) (false :: true :: h) c o) 1 := by
      transition
    rw [List.replicate_succ, List.cons_append, List.cons_append, save, Nat.add_comm (k + 1) 1]
    exact step.trans (ih _)

theorem skipSpan {k a} (ha : Span k a) (x h o : List Bool) :
    Exec (cfg skip (a ++ x) h (List.replicate k true) o)
      (cfg run x (save a h) [] o) (a.length + 1) := by
  induction ha generalizing h with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.replicate_zero, save]
    transition
  | @emit k a b _ ih =>
    have step : Exec (cfg skip (false :: b :: (a ++ x)) h (true :: List.replicate k true) o)
        (cfg skip (a ++ x) (false :: b :: false :: false :: h) (List.replicate k true) o) 1 := by
      transition
    rw [List.replicate_succ, List.cons_append, List.cons_append, save, save]
    exact (step.trans (ih _)).mono (by simp; omega)
  | @ret k a _ ih =>
    have step : Exec (cfg skip (true :: true :: (a ++ x)) h (true :: List.replicate k true) o)
        (cfg skip (a ++ x) (false :: true :: false :: true :: h) (List.replicate k true) o) 1 := by
      transition
    rw [List.replicate_succ, List.cons_append, List.cons_append, save, save]
    exact (step.trans (ih _)).mono (by simp; omega)
  | @addr k a j _ ih =>
    have step : Exec (cfg skip ((jump j ++ a) ++ x) h (true :: List.replicate k true) o)
        (cfg bypass (List.replicate j true ++ false :: (a ++ x))
          (false :: false :: false :: true :: h) (List.replicate k true) o) 1 := by
      simp only [jump, List.cons_append, List.append_assoc, List.nil_append]
      transition
    rw [List.replicate_succ, save_append]
    have e := step.trans (bypassAddr j _ _ _ _)
    exact (e.trans (ih (save (jump j) h))).mono (by simp; omega)

/-- A visit prints a word above the previous output, restoring the entire program
and any enclosing call frames before returning control to the caller. -/
def Visit (x w : List Bool) (t : ℕ) : Prop :=
  ∀ h o : List Bool, Exec (cfg run x h [] o) (cfg restore x h [] (w ++ o)) t

theorem Visit.mono {x w : List Bool} {s t : ℕ} (v : Visit x w s) (h : s ≤ t) : Visit x w t :=
  fun a o => (v a o).mono h

theorem stop (x : List Bool) : Visit (true :: true :: x) [] 3 := by
  intro h o
  have e : Exec (cfg run (true :: true :: x) h [] o)
      (cfg restore x (false :: true :: false :: true :: h) [] o) 1 := by transition
  exact e.trans (rewind [true, true] x h o)

theorem emit (b : Bool) {x w : List Bool} {t : ℕ} (v : Visit x w t) :
    Visit (false :: b :: x) (w ++ [b]) (t + 3) := by
  intro h o
  have e : Exec (cfg run (false :: b :: x) h [] o)
      (cfg run x (false :: b :: false :: false :: h) [] (b :: o)) 1 := by transition
  rw [List.append_assoc]
  exact (((e.trans (v _ _)).trans (rewind [false, b] x h _))).mono (by simp; omega)

/-- A call takes at most four steps per skipped bit and seven fixed steps, plus the times for
the child and for the remaining instructions. -/
theorem call {x a w u : List Bool} {t s k : ℕ} (ha : Span k a) (child : Visit x w t)
    (tail : Visit (a ++ x) u s) :
    Visit (jump k ++ (a ++ x)) (u ++ w) (4 * a.length + 7 + t + s) := by
  intro h o
  let h' := save (jump k) h
  have enter : Exec (cfg run (jump k ++ (a ++ x)) h [] o)
      (cfg skip (a ++ x) (true :: h') (List.replicate k true) o) (1 + (k + 1)) := by
    have e : Exec (cfg run (jump k ++ (a ++ x)) h [] o)
        (cfg count (List.replicate k true ++ false :: (a ++ x))
          (false :: false :: false :: true :: h) [] o) 1 := by
      simp only [jump, List.cons_append, List.append_assoc, List.nil_append]
      transition
    have g := loadCount k (a ++ x) (false :: false :: false :: true :: h) [] o
    rw [List.append_nil] at g
    exact e.trans g
  have mark : Exec (cfg restore (a ++ x) (true :: h') [] (w ++ o))
      (cfg run (a ++ x) h' [] (w ++ o)) 1 := by transition
  have go := enter.trans (skipSpan ha x _ _)
  have back := ((go.trans (child _ _)).trans (rewind a x _ _)).trans mark
  rw [List.append_assoc]
  exact ((back.trans (tail _ _)).trans (rewind (jump k) (a ++ x) h _)).mono
    (by rw [length_jump]; have := ha.le; omega)

/-- Literal instructions followed by return. -/
def literal (w : List Bool) := w.reverse.flatMap (fun b => [false, b]) ++ [true, true]

@[simp] theorem length_literal (w : List Bool) : (literal w).length = 2*w.length + 2 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    simp [literal] at ih ⊢
    omega

theorem visit_literal (w x : List Bool) : Visit (literal w ++ x) w (3*w.length + 3) := by
  induction w using List.reverseRecOn with
  | nil => exact stop x
  | append_singleton w b ih =>
    have h : literal (w ++ [b]) = false :: b :: literal w := by simp [literal]
    rw [h, List.cons_append, List.cons_append]
    exact (emit b ih).mono (by simp; omega)

theorem cleanup (x o : List Bool) :
    Exec (cfg clear x [] [] o) (machine.finish result o) (x.length + 1) := by
  induction x with
  | nil =>
    have h : machine.finish result o = (⟨none, none, bank [] [] [] o⟩ : Cfg) := by
      unfold Program.finish
      congr 1
      funext k
      cases k <;> rfl
    rw [h]
    transition
  | cons b x ih =>
    have e : Exec (cfg clear (b :: x) [] [] o) (cfg clear x [] [] o) 1 := by transition
    exact (e.trans ih).mono (by simp; omega)

/-- The top-level run starts and ends with empty scratch stacks, as required by TM2. -/
theorem Visit.computes {x w : List Bool} {t : ℕ} (v : Visit x w t) :
    machine.Computes tape result x w (t + x.length + 2) := by
  have h : machine.start tape x = cfg run x [] [] [] := by
    unfold Program.start cfg
    congr 1
    funext k
    cases k <;> rfl
  have endStep : Exec (cfg restore x [] [] w) (cfg clear x [] [] w) 1 := by transition
  have e := v [] []
  rw [List.append_nil] at e
  unfold Program.Computes
  rw [h]
  exact ((e.trans endStep).trans (cleanup _ _)).mono (by omega)

end ExplicitMajority.Printer.Unfold
