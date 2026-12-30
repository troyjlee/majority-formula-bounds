import MajorityLower.Numbers

/-! A piecewise affine certificate for the reserve at a side. The correction
t (m - z) sums to zero for z running through the normalized counts. -/
namespace MajorityLower
open Finset
noncomputable section

def slope (m : ℝ) := if m ≤ 17/10 then (0:ℝ) else if m ≤ 2 then 1/40 else lam

theorem pooled_scalar {m z : ℝ} (_hm : 0 ≤ m) (hz : 0 ≤ z) :
    m * max (lam-δ*z^p) 0 ≤ w*(1+z^p-al*z) + slope m*(m-z) := by
  have hp := Real.rpow_nonneg hz p
  rcases le_total (lam-δ*z^p) 0 with h|h
  · rw [max_eq_right h]; unfold slope
    split
    · norm_num [w,al]; linarith only [minAl_young hz]
    · split
      · norm_num [w,al]; linarith [mid1_young hz]
      · norm_num [w,al,lam]; linarith [last1_young hz]
  · rw [max_eq_left h]; unfold slope; split
    next h₁ =>
      have e := mul_le_mul_of_nonneg_right h₁ h
      norm_num [w,al,lam,δ] at e ⊢
      linarith only [small_young hz,e]
    next h₁ =>
      split
      next h₂ =>
        have e := mul_le_mul_of_nonneg_right (le_of_not_ge h₁) hp
        norm_num [w,al,lam,δ]
        linarith only [mid2_young hz,h₂,e]
      next h₂ =>
        have e := mul_le_mul_of_nonneg_right (le_of_not_ge h₂) hp
        norm_num [w,al,lam,δ]
        linarith only [last2_young hz,e]

theorem poolLaw : PoolLaw := by
  intro ι s X hx d
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have hd : 0 < d := by unfold d; exact_mod_cast card_pos.mpr h
  let m := (∑ i ∈ s, X i) / d^2
  have hm : 0 ≤ m := div_nonneg (sum_nonneg hx) (sq_nonneg _)
  have e (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, X j) * offer d (X i) ≤
      w * (d^p + (X i)^p - al*d^r*X i) + d^p*slope m*(m-X i/d) := by
    have hs := mul_le_mul_of_nonneg_left (pooled_scalar hm (div_nonneg (hx i hi) hd.le))
      (Real.rpow_nonneg hd.le p)
    have ex : (X i/d)^p = (X i)^p/d^p := Real.div_rpow (hx i hi) hd.le p
    have ee : d^(r-1) = d^p/d^2 := by
      rw [show r-1=p-↑(2:ℕ) by rw [p_eq]; push_cast; ring, Real.rpow_sub hd, Real.rpow_natCast]
    have hs' : d^r = d^p/d := by rw [powp hd.le, mul_div_cancel_right₀ _ hd.ne']
    have hdp := Real.rpow_pos_of_pos hd p
    have hm' : ∑ j ∈ s, X j = m*d^2 := (div_mul_cancel₀ _ (sq_pos_of_pos hd).ne').symm
    rw [offer, ee, hs', hm']
    rw [ex] at hs ⊢
    field_simp at hs ⊢
    linarith only [hs]
  rw [← sum_mul, mul_sum]
  have es := sum_le_sum e
  have z : ∑ i ∈ s, (m-X i/d) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [div_eq_mul_inv, ← sum_mul]
    change d*m - (∑ i ∈ s, X i)*d⁻¹ = 0
    dsimp [m]
    field_simp
    ring
  rw [sum_add_distrib, ← mul_sum _ _ (d^p*slope m), z, mul_zero, add_zero] at es
  exact es
end
end MajorityLower
