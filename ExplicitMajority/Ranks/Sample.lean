import ExplicitMajority.Ranks.Amplify
import ExplicitMajority.Global.Padding

/-!
# Sampled seeds and the estimates they need

Manuscript, proof of Lemma 4 (Ranks near an end). The seeds of Lemma 4 are ORs and ANDs of `k`
inputs sampled independently and uniformly, with replacement, from a column padded with
constants.
* `exists_orSample`, `exists_andSample`: with `A` of the `m` slots true, the OR of `k` samples
  accepts with probability `1 - (1 - A/m)^k` and the AND with probability `(A/m)^k`. Each sample
  is one slot, so the seeds have at most `k` leaves.
* `pow_sub_pow_ge`, `one_sub_pow_ge`: the increment `a^(k+1) - b^(k+1) ≥ (k+1) b^k (a - b)` and
  `(1 - y)^n ≥ 1/21` when `y ≤ 2/3` and `n y ≤ 1`. Together they bound the acceptance gap of a
  sampled seed from below.
* `card_weight_eq_le`, `card_weight_le_le`, `one_add_log_sq_le`: counting inputs of small weight,
  which bounds the factor `(1 + log N)²` of Lemma 3.
-/

namespace ExplicitMajority

open Formula RandFormula

/-! ### Folds of `List.ofFn` -/

theorem one_sub_boolInd_bigOr_ofFn {α : Type*} {k : ℕ} (f : Fin k → Formula α)
    (x : α → Bool) :
    1 - boolInd ((bigOr (List.ofFn f)).eval x) = ∏ j, (1 - boolInd ((f j).eval x)) := by
  rw [eval_bigOr]
  by_cases h : ∃ j, (f j).eval x = true
  · obtain ⟨j, hj⟩ := h
    have hany : (List.ofFn f).any (fun g => g.eval x) = true :=
      List.any_eq_true.mpr ⟨f j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩
    rw [hany, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp
  · have hany : (List.ofFn f).any (fun g => g.eval x) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨g, hg, hgx⟩ := List.any_eq_true.mp hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact h ⟨j, hgx⟩
    rw [hany, Finset.prod_eq_one]
    · simp
    · intro j _
      have : (f j).eval x = false := by
        rw [Bool.eq_false_iff]
        exact fun hj => h ⟨j, hj⟩
      simp [this]

theorem boolInd_bigAnd_ofFn {α : Type*} {k : ℕ} (f : Fin k → Formula α) (x : α → Bool) :
    boolInd ((bigAnd (List.ofFn f)).eval x) = ∏ j, boolInd ((f j).eval x) := by
  rw [eval_bigAnd]
  by_cases h : ∀ j, (f j).eval x = true
  · have hall : (List.ofFn f).all (fun g => g.eval x) = true := by
      rw [List.all_eq_true]
      intro g hg
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact h j
    rw [hall, Finset.prod_eq_one]
    · simp
    · intro j _
      simp [h j]
  · obtain ⟨j, hj⟩ : ∃ j, (f j).eval x = false := by
      by_contra hc
      exact h fun j => by
        by_contra hj
        exact hc ⟨j, by simpa using hj⟩
    have hall : (List.ofFn f).all (fun g => g.eval x) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have := List.all_eq_true.mp hc (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      rw [hj] at this
      exact absurd this (by decide)
    rw [hall, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp

theorem leaves_bigOr_ofFn {α : Type*} {k : ℕ} (f : Fin k → Formula α) :
    (bigOr (List.ofFn f)).leaves = ∑ j, (f j).leaves := by
  rw [leaves_bigOr, List.map_ofFn, List.sum_ofFn]
  rfl

theorem leaves_bigAnd_ofFn {α : Type*} {k : ℕ} (f : Fin k → Formula α) :
    (bigAnd (List.ofFn f)).leaves = ∑ j, (f j).leaves := by
  rw [leaves_bigAnd, List.map_ofFn, List.sum_ofFn]
  rfl

/-! ### Sampled seeds -/

/-- **OR of samples.** `k` independent uniform samples from `m` slots `a p`, joined by OR, accept
with probability `1 - (1 - A/m)^k`, where `A` counts the slots that accept. -/
theorem exists_orSample {α : Type*} {S : Type} [Fintype S] (hm : 0 < Fintype.card S)
    (a : S → Formula α) (ha : ∀ p, (a p).leaves ≤ 1) (k : ℕ) :
    ∃ R : RandFormula α, (∀ i, (R.F i).leaves ≤ k) ∧ ∀ x,
      R.prob x = 1 - (1 - (∑ p, boolInd ((a p).eval x)) / Fintype.card S) ^ k := by
  set m := Fintype.card S
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let R : RandFormula α :=
    { ι := Fin k → S
      μ := fun _ => ((m : ℝ) ^ k)⁻¹
      F := fun σ => bigOr (List.ofFn fun j => a (σ j))
      μ_nonneg := fun _ => by positivity
      μ_sum := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ (by positivity) }
  refine ⟨R, fun σ => ?_, fun x => ?_⟩
  · show (bigOr (List.ofFn fun j => a (σ j))).leaves ≤ k
    rw [leaves_bigOr_ofFn]
    calc ∑ j, (a (σ j)).leaves ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ => ha _
      _ = k := by simp
  · have hpow : (∑ p, (1 - boolInd ((a p).eval x))) ^ k =
        ∑ σ : Fin k → S, ∏ j, (1 - boolInd ((a (σ j)).eval x)) := Fintype.sum_pow _ k
    have h1 : 1 - R.prob x = (1 - (∑ p, boolInd ((a p).eval x)) / m) ^ k := by
      rw [one_sub_prob]
      show ∑ σ : Fin k → S,
          ((m : ℝ) ^ k)⁻¹ * (1 - boolInd ((bigOr (List.ofFn fun j => a (σ j))).eval x)) = _
      simp only [one_sub_boolInd_bigOr_ofFn]
      rw [← Finset.mul_sum, ← hpow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, one_sub_div hm'.ne', div_pow, inv_mul_eq_div]
    linarith

/-- **AND of samples.** `k` independent uniform samples from `m` slots `a p`, joined by AND,
accept with probability `(A/m)^k`, where `A` counts the slots that accept. -/
theorem exists_andSample {α : Type*} {S : Type} [Fintype S] (hm : 0 < Fintype.card S)
    (a : S → Formula α) (ha : ∀ p, (a p).leaves ≤ 1) (k : ℕ) :
    ∃ R : RandFormula α, (∀ i, (R.F i).leaves ≤ k) ∧ ∀ x,
      R.prob x = ((∑ p, boolInd ((a p).eval x)) / Fintype.card S) ^ k := by
  set m := Fintype.card S
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let R : RandFormula α :=
    { ι := Fin k → S
      μ := fun _ => ((m : ℝ) ^ k)⁻¹
      F := fun σ => bigAnd (List.ofFn fun j => a (σ j))
      μ_nonneg := fun _ => by positivity
      μ_sum := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ (by positivity) }
  refine ⟨R, fun σ => ?_, fun x => ?_⟩
  · show (bigAnd (List.ofFn fun j => a (σ j))).leaves ≤ k
    rw [leaves_bigAnd_ofFn]
    calc ∑ j, (a (σ j)).leaves ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ => ha _
      _ = k := by simp
  · have hpow : (∑ p, boolInd ((a p).eval x)) ^ k =
        ∑ σ : Fin k → S, ∏ j, boolInd ((a (σ j)).eval x) := Fintype.sum_pow _ k
    rw [prob]
    show ∑ σ : Fin k → S,
        ((m : ℝ) ^ k)⁻¹ * boolInd ((bigAnd (List.ofFn fun j => a (σ j))).eval x) = _
    simp only [boolInd_bigAnd_ofFn]
    rw [← Finset.mul_sum, ← hpow, div_pow, inv_mul_eq_div]

/-! ### Real estimates -/

/-- The increment of a power: `a^(k+1) - b^(k+1) ≥ (k + 1) b^k (a - b)` for `0 ≤ b ≤ a`. -/
theorem pow_sub_pow_ge {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * b ^ k * (a - b) ≤ a ^ (k + 1) - b ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbk : 0 ≤ b ^ k := pow_nonneg hb k
    have hab' : 0 ≤ a - b := by linarith
    have hterm : 0 ≤ ((k + 1 : ℕ) : ℝ) * b ^ k * (a - b) := by positivity
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    have h1 : b * (((k + 1 : ℕ) : ℝ) * b ^ k * (a - b)) ≤ a * (a ^ (k + 1) - b ^ (k + 1)) :=
      (mul_le_mul_of_nonneg_right hab hterm).trans
        (mul_le_mul_of_nonneg_left ih (hb.trans hab))
    have h1' : ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) * (a - b) ≤ a * (a ^ (k + 1) - b ^ (k + 1)) :=
      calc ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) * (a - b) = b * (((k + 1 : ℕ) : ℝ) * b ^ k * (a - b)) := by
            rw [pow_succ]
            ring
        _ ≤ _ := h1
    rw [e]
    push_cast at h1' ⊢
    linarith

/-- `(1 - y)^n ≥ 1/21` when `0 ≤ y ≤ 2/3` and `n y ≤ 1`. -/
theorem one_sub_pow_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 2 / 3) (n : ℕ) (hn : n * y ≤ 1) :
    1 / 21 ≤ (1 - y) ^ n := by
  have hpos := Real.exp_pos (3 * y)
  have h1 : Real.exp (-(3 * y)) ≤ 1 - y := by
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * y)
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - y) (sub_nonneg.mpr hq),
      mul_nonneg hy0 (mul_nonneg hy0 hy0)]
  have h2 : Real.exp (-(3 * y)) ^ n ≤ (1 - y) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (-3) ≤ Real.exp (n * -(3 * y)) := Real.exp_le_exp.mpr (by nlinarith)
  have h4 : 1 / 21 ≤ Real.exp (-3) := by
    have he : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h3' : Real.exp 3 < 21 := by
      rw [he]
      have := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      nlinarith [pow_le_pow_left₀ h0.le this.le 3]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 3) h3'.le
  linarith

/-! ### Counting inputs -/

theorem weight_eq_sum_boolInd {Q : ℕ} (x : Fin Q → Bool) :
    (weight x : ℝ) = ∑ i, boolInd (x i) := by
  simp only [weight, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [boolInd]

theorem weight_le {Q : ℕ} (x : Fin Q → Bool) : weight x ≤ Q := by
  calc weight x ≤ (Finset.univ : Finset (Fin Q)).card := Finset.card_filter_le _ _
    _ = Q := by simp

theorem card_weight_eq_le (Q j : ℕ) :
    (Finset.univ.filter fun x : Fin Q → Bool => weight x = j).card ≤ Q ^ j := by
  classical
  calc (Finset.univ.filter fun x : Fin Q → Bool => weight x = j).card
      ≤ ((Finset.univ : Finset (Fin Q)).powersetCard j).card := by
        refine Finset.card_le_card_of_injOn (fun x => Finset.univ.filter fun i => x i = true)
          (fun x hx => ?_) (fun x _ y _ hxy => ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_coe]
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
        · funext i
          have := congrArg (fun s : Finset (Fin Q) => i ∈ s) hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
          cases hx : x i <;> cases hy : y i <;> simp_all
    _ = Q.choose j := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ Q ^ j := Nat.choose_le_pow Q j

theorem card_weight_le_le {Q : ℕ} (hQ : 1 ≤ Q) (K : ℕ) :
    (Finset.univ.filter fun x : Fin Q → Bool => weight x ≤ K).card ≤ (2 * Q) ^ K := by
  classical
  have hsplit : (Finset.univ.filter fun x : Fin Q → Bool => weight x ≤ K) =
      (Finset.range (K + 1)).biUnion fun j => Finset.univ.filter fun x : Fin Q → Bool =>
        weight x = j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun h => ⟨weight x, by omega, rfl⟩, fun ⟨j, hj, h⟩ => by omega⟩
  rw [hsplit]
  calc _ ≤ ∑ j ∈ Finset.range (K + 1),
        (Finset.univ.filter fun x : Fin Q → Bool => weight x = j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (K + 1), Q ^ K := Finset.sum_le_sum fun j hj =>
        (card_weight_eq_le Q j).trans
          (Nat.pow_le_pow_right hQ (by simpa [Nat.lt_succ_iff] using hj))
    _ = (K + 1) * Q ^ K := by simp
    _ ≤ 2 ^ K * Q ^ K := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = (2 * Q) ^ K := (mul_pow 2 Q K).symm

/-- The factor `(1 + log N)²` of Lemma 3 for `N ≤ (2Q)^h` inputs. -/
theorem one_add_log_sq_le {N Q h : ℕ} (hQ : 1 ≤ Q) (hh : 1 ≤ h) (hN : N ≤ (2 * Q) ^ h) :
    (1 + Real.log N) ^ 2 ≤ 7 * (h : ℝ) ^ 2 * Real.log (2 * Q) ^ 2 := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL : Real.log 2 ≤ Real.log (2 * Q) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hlogN := Real.log_natCast_nonneg N
  have hNlog : Real.log N ≤ h * Real.log (2 * Q) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · rw [hN0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (by positivity) (by linarith)
    · have h1 : (N : ℝ) ≤ (2 * Q) ^ h := by exact_mod_cast hN
      calc Real.log N ≤ Real.log ((2 * Q) ^ h) :=
            Real.log_le_log (by exact_mod_cast hN0) h1
        _ = h * Real.log (2 * Q) := by rw [Real.log_pow]
  have hhL : Real.log 2 ≤ h * Real.log (2 * Q) := by nlinarith
  have hb : 1 + Real.log N ≤ 2.45 * (h * Real.log (2 * Q)) := by nlinarith
  have h0 : 0 ≤ 1 + Real.log N := by linarith
  nlinarith [pow_le_pow_left₀ h0 hb 2]

end ExplicitMajority
