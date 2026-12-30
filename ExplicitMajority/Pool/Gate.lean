import ExplicitMajority.Pool.Wiring
import ExplicitMajority.Pool.FirstPass
import ExplicitMajority.Ranks.CapTree

/-!
# The first comparison as monotone formulas on raw wires

The two signs are padded to a common height. Costs choose the rotations.
The inputs to this compiler are lists of formulas and their orientations,
independent of the assignment used to prove correctness.
-/

namespace ExplicitMajority.Pool

open Finset Routing Formula Round

variable {α : Type} {l r t n : ℕ}

def sample (xs : List α) (pad : α) (i : Fin n) := xs[i.val]?.getD pad

theorem sample_sum (f : α → ℕ) (xs : List α) (pad : α) (hp : f pad = 0)
    (hn : xs.length ≤ n) :
    ∑ i : Fin n, f (sample xs pad i) = value f xs := by
  let g : ℕ → ℕ := fun i => f (xs[i]?.getD pad)
  change (∑ i : Fin n, g i.val) = _
  rw [Fin.sum_univ_eq_sum_range g, ← sum_range_add_sum_Ico g hn,
    sum_eq_zero (s := Ico xs.length n) (fun i hi => by
      simp [g, List.getElem?_eq_none (mem_Ico.mp hi).1, hp]), add_zero,
    ← Fin.sum_univ_eq_sum_range]
  have he : value f xs = ∑ i, f (xs.get i) := by
    simpa only [List.ofFn_get] using value_ofFn f xs.get
  rw [he]
  exact sum_congr rfl fun i _ => by simp [g]

theorem sample_le (f : α → ℕ) (xs : List α) (pad : α) (hp : f pad = 0) (n : ℕ) :
    ∑ i : Fin n, f (sample xs pad i) ≤ value f xs := by
  rcases le_total xs.length n with h|h
  · exact (sample_sum f xs pad hp h).le
  rw [← sample_sum f xs pad hp le_rfl]
  let g : ℕ → ℕ := fun i => f (xs[i]?.getD pad)
  change (∑ i : Fin n, g i.val) ≤ ∑ i : Fin xs.length, g i.val
  rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  exact sum_le_sum_of_subset (range_mono h)

def flag (b : Bool) (x : α → Bool) (F : Formula α) : Bool :=
  if b then !F.eval x else F.eval x

theorem flag_pad (b : Bool) (x : α → Bool) : flag b x (.const b) = false := by
  cases b <;> rfl

abbrev Columns (l r t : ℕ) (α : Type) := Wiring (Formula α) l r t

namespace Wiring

variable (W : Columns l r t α) (G : Graphs)

def raw (b : Bool) (j : Fin r) (i : Fin (maxHeight l t)) :=
  sample (W.column G (.const b) j) (.const b) i

theorem raw_charge (b : Bool) (c : α → ℕ) :
    (∑ j, ∑ i, (W.raw G b j i).charge c) ≤ W.cost (Formula.charge c) := by
  rw [← W.column_cost G (.const b) (Formula.charge c) rfl]
  exact sum_le_sum fun j _ => sample_le (Formula.charge c)
    (W.column G (.const b) j) (.const b) rfl _

theorem raw_marks (hr : 0 < r) (b : Bool) (x : α → Bool) (ho : W.Sorted (flag b x))
    {q : ℕ} {y : Fin (size l r t) → Bool} (hp : (W.inputs (flag b x)).Valid q b y)
    (j : Fin r) :
    weight (fun i => flag b x (W.raw G b j i)) = (W.inputs (flag b x)).total G j := by
  have hz : unitMark (flag b x) (.const b) = 0 := by simp [unitMark, flag_pad]
  unfold raw
  rw [weight_sum, sample_sum _ _ _ hz (W.column_length G _ j hr hp),
    column_count _ _ (flag_pad b x) ho]

end Wiring

variable (G : Graphs) (W V : Columns l r t α)

def pair (j : Fin r) : Fin (maxHeight l t) ⊕ Fin (maxHeight l t) → Formula α :=
  Sum.elim (W.raw G false j) (V.raw G true j)

def gate (c : α → ℕ) (K : ℕ) (j : Fin r) (i : Fin (2*K)) : Formula α :=
  let σ := pair G W V j
  (signedRankFor (maxHeight l t) K ((i.val:ℤ)+1-K) (fun k => (σ k).charge c)).subst σ

theorem gate_eval (c : α → ℕ) (K : ℕ) (j : Fin r) (i : Fin (2*K))
    (hr : 0 < r) (x : α → Bool) (hw : W.Sorted (flag false x)) (hv : V.Sorted (flag true x))
    {q : ℕ} {y : Fin (size l r t) → Bool}
    (hp : (W.inputs (flag false x)).Valid q false y)
    (hq : (V.inputs (flag true x)).Valid q true y) :
    (gate G W V c K j i).eval x =
      decide ((i.val:ℤ)+1-K ≤ clipSigned ((W.inputs (flag false x)).total G j)
        ((V.inputs (flag true x)).total G j) K) := by
  rw [gate, eval_subst, eval_signedRankFor, ← W.raw_marks G hr false x hw hp,
    ← V.raw_marks G hr true x hv hq]
  simp only [clipSigned, Nat.cast_min]
  rfl

end ExplicitMajority.Pool
