import ExplicitMajority.Printer.Encoding
import Mathlib.Tactic.DeriveFintype

/-!
# Composing binary stack programs

A program has finitely many labels, states and stacks. All stacks hold bits. The two
programs share the stack bank and agree on which stack holds the intermediate word.
The compiler rewrites the first program's halts into jumps to the second. No simulation
overhead is needed in TM2 steps.
-/

namespace ExplicitMajority.Printer

open Turing StateTransition

/-- Reachability in at most the given number of steps, as a proposition. -/
def Runs {S : Type} (step : S → Option S) (a b : S) (t : ℕ) : Prop :=
  Nonempty (EvalsToInTime step a (some b) t)

namespace Runs

variable {S : Type} {step : S → Option S} {a b c : S} {t u : ℕ}

theorem refl (step : S → Option S) (a : S) : Runs step a a 0 :=
  ⟨EvalsToInTime.refl step a⟩

theorem one (h : step a = some b) : Runs step a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem trans (h : Runs step a b t) (g : Runs step b c u) : Runs step a c (t + u) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step t u a b _ h g⟩

theorem mono (h : Runs step a b t) (ht : t ≤ u) : Runs step a b u := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans ht⟩⟩

private theorem lift_iter {T : Type} {next : T → Option T} (φ : S → T)
    (hs : ∀ x y, step x = some y → next (φ x) = some (φ y)) (k : ℕ)
    (h : (flip bind step)^[k] (some a) = some b) :
    (flip bind next)^[k] (some (φ a)) = some (φ b) := by
  induction k generalizing a with
  | zero => simp_all
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind step)^[k] (step a) = some b at h
    change (flip bind next)^[k] (next (φ a)) = some (φ b)
    cases ha : step a with
    | none =>
      rw [ha, Function.iterate_fixed (show flip bind step none = none from rfl)] at h
      contradiction
    | some d =>
      rw [hs _ _ ha]
      rw [ha] at h
      exact ih h

theorem lift {T : Type} {next : T → Option T} (φ : S → T)
    (hs : ∀ x y, step x = some y → next (φ x) = some (φ y))
    (h : Runs step a b t) : Runs next (φ a) (φ b) t := by
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨h.steps, lift_iter φ hs _ h.evals_in_steps⟩, h.steps_le_m⟩⟩

end Runs

abbrev BitStmt (K L S : Type) := TM2.Stmt (fun _ : K => Bool) L S
abbrev BitCfg (K L S : Type) := TM2.Cfg (fun _ : K => Bool) L S

structure Program (K : Type) where
  Label : Type
  State : Type
  [labelFin : Fintype Label]
  [stateFin : Fintype State]
  main : Label
  init : State
  code : Label → BitStmt K Label State

attribute [instance] Program.labelFin Program.stateFin

namespace Program

variable {K : Type} [DecidableEq K]

abbrev Cfg (A : Program K) := BitCfg K A.Label A.State

def start (A : Program K) (i : K) (w : List Bool) : A.Cfg :=
  ⟨some A.main, A.init, fun k => if k = i then w else []⟩

def finish (A : Program K) (o : K) (w : List Bool) : A.Cfg :=
  ⟨none, A.init, fun k => if k = o then w else []⟩

def Computes (A : Program K) (i o : K) (x y : List Bool) (t : ℕ) : Prop :=
  Runs (TM2.step A.code) (A.start i x) (A.finish o y) t

section Translate

variable {L S L' S' : Type}

/-- Embed a statement into larger sets of labels and states, specifying its continuation. -/
def translate (lab : L → L') (read : S' → S) (put : S → S') (done : Option L') :
    BitStmt K L S → BitStmt K L' S'
  | .push i f q => .push i (f ∘ read) (translate lab read put done q)
  | .pop i f q => .pop i (fun s a => put (f (read s) a)) (translate lab read put done q)
  | .peek i f q => .peek i (fun s a => put (f (read s) a)) (translate lab read put done q)
  | .load f q => .load (put ∘ f ∘ read) (translate lab read put done q)
  | .branch f p q =>
    .branch (f ∘ read) (translate lab read put done p) (translate lab read put done q)
  | .goto f => .goto (lab ∘ f ∘ read)
  | .halt => match done with
    | some l => .goto (fun _ => l)
    | none => .halt

def embed (lab : L → L') (put : S → S') (done : Option L') (c : BitCfg K L S) :
    BitCfg K L' S' :=
  ⟨c.l.elim done (fun i => some (lab i)), put c.var, c.stk⟩

theorem translate_correct (lab : L → L') (read : S' → S) (put : S → S')
    (h : Function.LeftInverse read put) (done : Option L') (q : BitStmt K L S)
    (s : S) (stk : K → List Bool) :
    TM2.stepAux (translate lab read put done q) (put s) stk =
      embed lab put done (TM2.stepAux q s stk) := by
  induction q generalizing s stk with
  | branch f p q hp hq =>
    simp only [translate, TM2.stepAux, Function.comp_apply, h _, hp, hq]
    cases f s <;> rfl
  | halt => cases done <;> rfl
  | goto f => simp only [translate, TM2.stepAux, Function.comp_apply, h _]; rfl
  | _ => simp only [translate, TM2.stepAux, Function.comp_apply, h _, *]

theorem embed_step (lab : L → L') (read : S' → S) (put : S → S')
    (h : Function.LeftInverse read put) (done : Option L') (p : L → BitStmt K L S)
    (p' : L' → BitStmt K L' S')
    (hp : ∀ i, p' (lab i) = translate lab read put done (p i))
    (a b : BitCfg K L S) (hab : TM2.step p a = some b) :
    TM2.step p' (embed lab put done a) = some (embed lab put done b) := by
  rcases a with ⟨_ | i, s, stk⟩
  · contradiction
  · simp only [TM2.step, Option.some.injEq] at hab
    subst b
    change some (TM2.stepAux (p' (lab i)) (put s) stk) = _
    rw [hp, translate_correct lab read put h]

end Translate

def seq (A B : Program K) : Program K where
  Label := A.Label ⊕ B.Label
  State := A.State × B.State
  main := .inl A.main
  init := (A.init, B.init)
  code := Sum.elim
    (fun i => translate Sum.inl Prod.fst (fun s => (s, B.init)) (some (.inr B.main)) (A.code i))
    (fun j => translate Sum.inr Prod.snd (fun s => (A.init, s)) none (B.code j))

theorem seq_computes (A B : Program K) {i j k : K} {x y z : List Bool} {t u : ℕ}
    (ha : A.Computes i j x y t) (hb : B.Computes j k y z u) :
    (A.seq B).Computes i k x z (t + u) := by
  have left := Runs.lift _ (embed_step Sum.inl Prod.fst (fun s => (s, B.init))
    (fun _ => rfl) (some (.inr B.main)) A.code (A.seq B).code (fun _ => rfl)) ha
  have right := Runs.lift _ (embed_step Sum.inr Prod.snd (fun s => (A.init, s))
    (fun _ => rfl) none B.code (A.seq B).code (fun _ => rfl)) hb
  exact left.trans right

variable [Fintype K]

abbrev machine (A : Program K) (i o : K) : FinTM2 :=
  .mk i o (fun _ => Bool) A.Label A.main A.State A.init A.code

theorem polyPrinter_of_computes (A : Program K) (i o : K) (build : Builder)
    (p : Polynomial ℕ)
    (h : ∀ q, A.Computes i o (encodeQuery q) (output build q) (p.eval (encodeQuery q).length)) :
    PolyPrinter build := by
  let aux : TM2ComputableAux Bool Bool :=
    ⟨A.machine i o, Equiv.refl Bool, Equiv.refl Bool⟩
  have run (q : Query) : Nonempty (TM2OutputsInTime (A.machine i o)
      (encodeQuery q) (some (output build q)) (p.eval (encodeQuery q).length)) := by
    exact h q
  refine ⟨⟨aux, p, fun q => ?_⟩, fun k => (inferInstance : Finite Bool)⟩
  change TM2OutputsInTime (A.machine i o) ((encodeQuery q).map id)
    (some ((output build q).map id)) _
  rw [List.map_id, List.map_id]
  exact Classical.choice (run q)

end Program

end ExplicitMajority.Printer
