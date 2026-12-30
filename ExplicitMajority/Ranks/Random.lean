import ExplicitMajority.Formula.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random formulas

Manuscript, Lemma 3 (Amplification, Valiant). A *random formula* is a finite family of formulas
`F i` with weights `μ i ≥ 0` summing to one, and `prob R x` is the probability that it accepts
`x`.

* `and2 R S` and `or2 R S` join independent samples of `R` and `S` by AND and by OR. Their
  acceptance probabilities are `p q` and `1 - (1 - p) (1 - q)` (`prob_and2`, `prob_or2`).
* `amp R` is Valiant's step `(F₁ ∨ F₂) ∧ (F₃ ∨ F₄)` on four independent samples. Its acceptance
  probability is `valiantMap p = (1 - (1 - p)²)²` (`prob_amp`), and it has at most four times as
  many leaves (`leaves_amp`). `ampIter R n` repeats the step `n` times.
* `mix R a b` takes a sample of `R` with probability `a`, the constant `true` with probability
  `b` and the constant `false` otherwise (`prob_mix`). Constants cost nothing. `mix2 R S a` takes
  a sample of `R` with probability `a` and otherwise a sample of `S` (`prob_mix2`).
* `exists_correct` is the probabilistic method. If the expected number of errors on a finite set
  of inputs is below one, some formula of the family makes no error there.

Random formulas only appear in proofs. The formulas that later constructions print come from the
deterministic search in `Ranks/Search.lean`.
-/

namespace ExplicitMajority

open Formula

/-- `1` if `b` holds and `0` otherwise. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem boolInd_true : boolInd true = 1 := rfl

@[simp] theorem boolInd_false : boolInd false = 0 := rfl

theorem boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by
  cases b <;> simp

theorem boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by
  cases b <;> simp

theorem boolInd_and (a b : Bool) : boolInd (a && b) = boolInd a * boolInd b := by
  cases a <;> cases b <;> simp

theorem one_sub_boolInd_or (a b : Bool) :
    1 - boolInd (a || b) = (1 - boolInd a) * (1 - boolInd b) := by
  cases a <;> cases b <;> simp

/-- A random formula: finitely many formulas `F i` with weights `μ i ≥ 0` summing to one. -/
structure RandFormula (α : Type*) where
  /-- The index type of the family. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The weights: `μ i` is the probability of `F i`. -/
  μ : ι → ℝ
  /-- The formulas. -/
  F : ι → Formula α
  μ_nonneg : ∀ i, 0 ≤ μ i
  μ_sum : ∑ i, μ i = 1

attribute [instance] RandFormula.fintype

/-- Valiant's map: the acceptance probability of `(F₁ ∨ F₂) ∧ (F₃ ∨ F₄)` when each of four
independent formulas accepts with probability `p`. -/
def valiantMap (p : ℝ) : ℝ := (1 - (1 - p) ^ 2) ^ 2

namespace RandFormula

variable {α : Type*}

/-- The probability that the random formula accepts `x`. -/
def prob (R : RandFormula α) (x : α → Bool) : ℝ :=
  ∑ i, R.μ i * boolInd ((R.F i).eval x)

theorem prob_nonneg (R : RandFormula α) (x : α → Bool) : 0 ≤ R.prob x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (R.μ_nonneg i) (boolInd_nonneg _)

theorem one_sub_prob (R : RandFormula α) (x : α → Bool) :
    1 - R.prob x = ∑ i, R.μ i * (1 - boolInd ((R.F i).eval x)) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, R.μ_sum, prob]

theorem prob_le_one (R : RandFormula α) (x : α → Bool) : R.prob x ≤ 1 := by
  have h := R.one_sub_prob x
  have : 0 ≤ ∑ i, R.μ i * (1 - boolInd ((R.F i).eval x)) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (R.μ_nonneg i) (sub_nonneg.mpr (boolInd_le_one _))
  linarith

/-! ### Independent combinations -/

/-- Independent samples of `R` and `S`, joined by AND. -/
def and2 (R S : RandFormula α) : RandFormula α where
  ι := R.ι × S.ι
  μ i := R.μ i.1 * S.μ i.2
  F i := .and (R.F i.1) (S.F i.2)
  μ_nonneg i := mul_nonneg (R.μ_nonneg _) (S.μ_nonneg _)
  μ_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul_sum, R.μ_sum, S.μ_sum, one_mul]

/-- Independent samples of `R` and `S`, joined by OR. -/
def or2 (R S : RandFormula α) : RandFormula α where
  ι := R.ι × S.ι
  μ i := R.μ i.1 * S.μ i.2
  F i := .or (R.F i.1) (S.F i.2)
  μ_nonneg i := mul_nonneg (R.μ_nonneg _) (S.μ_nonneg _)
  μ_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul_sum, R.μ_sum, S.μ_sum, one_mul]

theorem prob_and2 (R S : RandFormula α) (x : α → Bool) :
    (R.and2 S).prob x = R.prob x * S.prob x := by
  rw [prob, prob, prob, Finset.sum_mul_sum]
  show ∑ i : R.ι × S.ι, R.μ i.1 * S.μ i.2 * boolInd ((R.F i.1).eval x && (S.F i.2).eval x) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [boolInd_and]
  ring

theorem prob_or2 (R S : RandFormula α) (x : α → Bool) :
    (R.or2 S).prob x = 1 - (1 - R.prob x) * (1 - S.prob x) := by
  have h : 1 - (R.or2 S).prob x = (1 - R.prob x) * (1 - S.prob x) := by
    rw [one_sub_prob, one_sub_prob, one_sub_prob, Finset.sum_mul_sum]
    show ∑ i : R.ι × S.ι, R.μ i.1 * S.μ i.2 *
        (1 - boolInd ((R.F i.1).eval x || (S.F i.2).eval x)) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [one_sub_boolInd_or]
    ring
  linarith

theorem leaves_and2 {R S : RandFormula α} {s s' : ℕ} (hR : ∀ i, (R.F i).leaves ≤ s)
    (hS : ∀ i, (S.F i).leaves ≤ s') (i : (R.and2 S).ι) : ((R.and2 S).F i).leaves ≤ s + s' :=
  Nat.add_le_add (hR i.1) (hS i.2)

theorem leaves_or2 {R S : RandFormula α} {s s' : ℕ} (hR : ∀ i, (R.F i).leaves ≤ s)
    (hS : ∀ i, (S.F i).leaves ≤ s') (i : (R.or2 S).ι) : ((R.or2 S).F i).leaves ≤ s + s' :=
  Nat.add_le_add (hR i.1) (hS i.2)

/-- Valiant's step: `(F₁ ∨ F₂) ∧ (F₃ ∨ F₄)` on four independent samples of `R`. -/
def amp (R : RandFormula α) : RandFormula α := (R.or2 R).and2 (R.or2 R)

theorem prob_amp (R : RandFormula α) (x : α → Bool) : R.amp.prob x = valiantMap (R.prob x) := by
  rw [amp, prob_and2, prob_or2, valiantMap]
  ring

theorem leaves_amp {R : RandFormula α} {s : ℕ} (hR : ∀ i, (R.F i).leaves ≤ s) (i : R.amp.ι) :
    (R.amp.F i).leaves ≤ 4 * s :=
  (leaves_and2 (leaves_or2 hR hR) (leaves_or2 hR hR) i).trans (by omega)

/-- `n` amplification steps. -/
def ampIter (R : RandFormula α) : ℕ → RandFormula α
  | 0 => R
  | n + 1 => (ampIter R n).amp

theorem prob_ampIter (R : RandFormula α) (x : α → Bool) (n : ℕ) :
    (R.ampIter n).prob x = valiantMap^[n] (R.prob x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ampIter, prob_amp, ih, Function.iterate_succ_apply']

theorem leaves_ampIter {R : RandFormula α} {s : ℕ} (hR : ∀ i, (R.F i).leaves ≤ s) (n : ℕ)
    (i : (R.ampIter n).ι) : ((R.ampIter n).F i).leaves ≤ 4 ^ n * s := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact hR i
  | succ n ih =>
    have := leaves_amp ih i
    rw [pow_succ]
    simp only [ampIter] at this ⊢
    linarith

/-- With probability `a` a sample of `R`, with probability `b` the constant `true`, and
otherwise the constant `false`. -/
def mix (R : RandFormula α) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    RandFormula α where
  ι := R.ι ⊕ Bool
  μ := Sum.elim (fun i => a * R.μ i) fun c => if c then b else 1 - a - b
  F := Sum.elim R.F fun c => .const c
  μ_nonneg := by
    rintro (i | c)
    · exact mul_nonneg ha (R.μ_nonneg i)
    · cases c
      · simp only [Sum.elim_inr, Bool.false_eq_true, ite_false]
        linarith
      · simpa using hb
  μ_sum := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false,
      ← Finset.mul_sum, R.μ_sum]
    ring

theorem prob_mix (R : RandFormula α) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (x : α → Bool) : (R.mix a b ha hb hab).prob x = a * R.prob x + b := by
  rw [prob]
  show ∑ i : R.ι ⊕ Bool, Sum.elim (fun i => a * R.μ i) (fun c => if c then b else 1 - a - b) i *
      boolInd ((Sum.elim R.F (fun c => Formula.const c) i).eval x) = _
  rw [Fintype.sum_sum_type, Fintype.sum_bool, prob, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, Formula.eval, ite_true, Bool.false_eq_true, ite_false,
    boolInd_true, boolInd_false, mul_one, mul_zero, add_zero, mul_assoc]

theorem leaves_mix {R : RandFormula α} {s : ℕ} (hR : ∀ i, (R.F i).leaves ≤ s) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (i : (R.mix a b ha hb hab).ι) :
    ((R.mix a b ha hb hab).F i).leaves ≤ s := by
  rcases i with i | c
  · exact hR i
  · exact Nat.zero_le _

/-- A sample of `R` with probability `a`, and otherwise a sample of `S`. -/
def mix2 (R S : RandFormula α) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : RandFormula α where
  ι := R.ι ⊕ S.ι
  μ := Sum.elim (fun i => a * R.μ i) fun j => (1 - a) * S.μ j
  F := Sum.elim R.F S.F
  μ_nonneg := by
    rintro (i | j)
    · exact mul_nonneg ha (R.μ_nonneg i)
    · exact mul_nonneg (by linarith) (S.μ_nonneg j)
  μ_sum := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, R.μ_sum, S.μ_sum]
    ring

theorem prob_mix2 (R S : RandFormula α) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (x : α → Bool) :
    (R.mix2 S a ha ha1).prob x = a * R.prob x + (1 - a) * S.prob x := by
  rw [prob]
  show ∑ i : R.ι ⊕ S.ι, Sum.elim (fun i => a * R.μ i) (fun j => (1 - a) * S.μ j) i *
      boolInd ((Sum.elim R.F S.F i).eval x) = _
  rw [Fintype.sum_sum_type, prob, prob, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]

theorem leaves_mix2 {R S : RandFormula α} {s : ℕ} (hR : ∀ i, (R.F i).leaves ≤ s)
    (hS : ∀ i, (S.F i).leaves ≤ s) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (i : (R.mix2 S a ha ha1).ι) : ((R.mix2 S a ha ha1).F i).leaves ≤ s := by
  rcases i with i | j
  · exact hR i
  · exact hS j

/-! ### The probabilistic method -/

/-- **Probabilistic method.** If the expected number of errors on `Acc` (should accept) and `Rej`
(should reject) is below one, some formula of the family is correct on all of them. -/
theorem exists_correct (R : RandFormula α) (Acc Rej : Finset (α → Bool))
    (h : ∑ x ∈ Acc, (1 - R.prob x) + ∑ x ∈ Rej, R.prob x < 1) :
    ∃ i, (∀ x ∈ Acc, (R.F i).eval x = true) ∧ ∀ x ∈ Rej, (R.F i).eval x = false := by
  set err : R.ι → ℝ := fun i => ∑ x ∈ Acc, (1 - boolInd ((R.F i).eval x)) +
    ∑ x ∈ Rej, boolInd ((R.F i).eval x) with herr
  have key : ∑ i, R.μ i * err i = ∑ x ∈ Acc, (1 - R.prob x) + ∑ x ∈ Rej, R.prob x := by
    simp only [one_sub_prob]
    simp only [herr, prob, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Rej)]
  obtain ⟨i, hi⟩ : ∃ i, err i < 1 := by
    by_contra hall
    have hall' : ∀ i, 1 ≤ err i := fun i => not_lt.mp fun hlt => hall ⟨i, hlt⟩
    have : ∑ i, R.μ i * 1 ≤ ∑ i, R.μ i * err i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hall' i) (R.μ_nonneg i)
    rw [key] at this
    simp only [mul_one, R.μ_sum] at this
    linarith
  have hA : 0 ≤ ∑ x ∈ Acc, (1 - boolInd ((R.F i).eval x)) :=
    Finset.sum_nonneg fun x _ => sub_nonneg.mpr (boolInd_le_one _)
  have hR : 0 ≤ ∑ x ∈ Rej, boolInd ((R.F i).eval x) :=
    Finset.sum_nonneg fun x _ => boolInd_nonneg _
  refine ⟨i, fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hne
    have h1 := Finset.single_le_sum (f := fun x => 1 - boolInd ((R.F i).eval x))
      (fun x _ => sub_nonneg.mpr (boolInd_le_one _)) hx
    simp only [Bool.not_eq_true] at hne
    simp only [hne, boolInd_false, sub_zero] at h1
    simp only [herr] at hi
    linarith
  · by_contra hne
    have h1 := Finset.single_le_sum (f := fun x => boolInd ((R.F i).eval x))
      (fun x _ => boolInd_nonneg _) hx
    simp only [Bool.not_eq_false] at hne
    simp only [hne, boolInd_true] at h1
    simp only [herr] at hi
    linarith

end RandFormula

end ExplicitMajority
