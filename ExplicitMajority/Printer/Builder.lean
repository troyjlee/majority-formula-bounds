import ExplicitMajority.Printer.Circuit

/-!
# Building a circuit without expanding its inputs

Nonconstant wires are addressed by the length of the table at the moment of insertion.
Prepending rows therefore preserves every existing address. Constants are represented
directly, and a gate with a constant argument is folded before allocating its row.
-/

namespace ExplicitMajority.Printer

open Formula List

inductive Key
  | bit (b : Bool)
  | ref (id : ℕ)

namespace Key

variable {n : ℕ}

def Represents (c : Circuit n) : Key → Formula (Fin n) → Prop
  | bit b, f => f = .const b
  | ref i, f => i ≤ c.length ∧ c.tree (c.length - i) = f ∧ f.constVal? = none

theorem tree_drop (c : Circuit n) (i : ℕ) : Circuit.tree (c.drop i) 0 = c.tree i := by
  induction c generalizing i with
  | nil => simp [Circuit.tree]
  | cons a c ih =>
    cases i
    · rfl
    · exact ih _

theorem Represents.extend {c c' : Circuit n} {a : Key} {f : Formula (Fin n)}
    (h : Represents c a f) (h' : c <:+ c') : Represents c' a f := by
  cases a with
  | bit b => exact h
  | ref i =>
    obtain ⟨hi, he, hf⟩ := h
    refine ⟨hi.trans h'.length_le, ?_, hf⟩
    obtain ⟨p, rfl⟩ := h'
    rw [← tree_drop, length_append, Nat.add_sub_assoc hi, ← drop_drop, drop_left, tree_drop]
    exact he

/-- The row at the head of the result is the requested output. -/
def finish (c : Circuit n) : Key → Circuit n
  | bit b => [.value b]
  | ref i => c.drop (c.length - i)

theorem Represents.finish_eq {c : Circuit n} {a : Key} {f : Formula (Fin n)}
    (h : Represents c a f) : (finish c a).tree 0 = f := by
  cases a with
  | bit b => exact (show f = .const b from h).symm
  | ref i => exact (tree_drop c _).trans (show c.tree _ = f from h.2.1)

theorem finish_length (c : Circuit n) (a : Key) : (finish c a).length ≤ c.length + 1 := by
  cases a <;> simp [finish]
  omega

def inputs (n : ℕ) : Circuit n := List.ofFn Node.input

def index (i : Fin n) := ref (n - i.val)

theorem index_valid (i : Fin n) : Represents (inputs n) (index i) (.var i) := by
  refine ⟨by simp [inputs], ?_, rfl⟩
  have h : i.val < (inputs n).length := by simp [inputs]
  rw [← tree_drop, show (inputs n).length - (n - i.val) = i.val by simp [inputs]; omega,
    List.drop_eq_getElem_cons h]
  simp [inputs, Circuit.tree]

def insert (d : Bool) (c : Circuit n) : Key → Key → Circuit n × Key
  | bit b, y => (c, if b = d then bit b else y)
  | x, bit b => (c, if b = d then bit b else x)
  | ref i, ref j => (.gate d (c.length-i) (c.length-j) :: c, ref (c.length + 1))

def combine (d : Bool) (f g : Formula (Fin n)) := if d then mkOr f g else mkAnd f g

theorem insert_spec {c : Circuit n} {x y : Key} {f g : Formula (Fin n)} (d : Bool)
    (hx : Represents c x f) (hy : Represents c y g) :
    let z := insert d c x y
    c <:+ z.1 ∧ z.1.length ≤ c.length + 1 ∧ Represents z.1 z.2 (combine d f g) := by
  cases x with
  | bit b =>
    have he : f = .const b := hx
    subst f
    cases d <;> cases b <;> simp [insert] <;> first | exact hy | rfl
  | ref i =>
    obtain ⟨hi, hf, ef⟩ := hx
    cases y with
    | bit b =>
      have he : g = .const b := hy
      subst g
      have e (t : Bool) : (Formula.const (α := Fin n) t).constVal? = some t := rfl
      cases d <;> cases b <;>
        simp [insert, combine, mkOr, mkAnd, e, ef, Represents, hi, hf]
    | ref j =>
      obtain ⟨hj, hg, eg⟩ := hy
      refine ⟨List.suffix_cons _ _, le_rfl, le_rfl, ?_, ?_⟩
      · cases d <;> simp [insert, Circuit.tree, Circuit.join, combine, mkOr, mkAnd, ef, eg, hf, hg]
      · cases d <;> simp [combine, mkOr, mkAnd, ef, eg] <;> rfl

variable {α : Type}

/-- Substitute pointers into a local formula, inserting only its own gates. -/
def add (ptr : α → Key) (c : Circuit n) : Formula α → Circuit n × Key
  | .var i => (c, ptr i)
  | .const b => (c, bit b)
  | .and f g =>
    let a := add ptr c f
    let b := add ptr a.1 g
    insert false b.1 a.2 b.2
  | .or f g =>
    let a := add ptr c f
    let b := add ptr a.1 g
    insert true b.1 a.2 b.2

theorem add_spec (ptr : α → Key) (σ : α → Formula (Fin n)) (c : Circuit n)
    (h : ∀ i, Represents c (ptr i) (σ i).simplify) (f : Formula α) :
    let z := add ptr c f
    c <:+ z.1 ∧ z.1.length ≤ c.length + f.size ∧
      Represents z.1 z.2 (f.subst σ).simplify := by
  induction f generalizing c with
  | var i => exact ⟨by simp [add], Nat.le_succ _, h i⟩
  | const b => exact ⟨by simp [add], Nat.le_succ _, rfl⟩
  | and f g ihf ihg | or f g ihf ihg =>
    obtain ⟨hf, lf, vf⟩ := ihf c h
    obtain ⟨hg, lg, vg⟩ := ihg _ (fun i => (h i).extend hf)
    have step (d : Bool) := insert_spec d (vf.extend hg) vg
    first
    | obtain ⟨he, le, ve⟩ := step false
      refine ⟨hf.trans (hg.trans he), ?_, ve⟩
      simp only [add, size]
      omega
    | obtain ⟨he, le, ve⟩ := step true
      refine ⟨hf.trans (hg.trans he), ?_, ve⟩
      simp only [add, size]
      omega

/-- Append a whole layer, with separate pointers to all the outputs. -/
def bank (ptr : α → Key) (c : Circuit n) :
    (m : ℕ) → (Fin m → Formula α) → Circuit n × (Fin m → Key)
  | 0, _ => (c, Fin.elim0)
  | m+1, w =>
    let a := add ptr c (w 0)
    let b := bank ptr a.1 m (fun i => w i.succ)
    (b.1, Fin.cons a.2 b.2)

theorem bank_spec (ptr : α → Key) (σ : α → Formula (Fin n)) (c : Circuit n)
    (h : ∀ i, Represents c (ptr i) (σ i).simplify) (m : ℕ) (w : Fin m → Formula α) :
    let z := bank ptr c m w
    c <:+ z.1 ∧ z.1.length ≤ c.length + ∑ i, (w i).size ∧
      ∀ i, Represents z.1 (z.2 i) ((w i).subst σ).simplify := by
  induction m generalizing c with
  | zero => simp [bank]
  | succ m ih =>
    obtain ⟨ha, la, va⟩ := add_spec ptr σ c h (w 0)
    obtain ⟨hb, lb, vb⟩ := ih _ (fun i => (h i).extend ha) (fun i => w i.succ)
    simp only [bank, Fin.sum_univ_succ]
    refine ⟨ha.trans hb, by omega, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact va.extend hb
    | succ j => rw [Fin.cons_succ]; exact vb j

end Key

end ExplicitMajority.Printer
