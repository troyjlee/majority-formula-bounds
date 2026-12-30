import MajorityLower.Bottom

/-! Lower bounds for the part of the score supplied by capped gains. -/
namespace MajorityLower
noncomputable section
variable {x y A H v Z : ℝ}

def G (v H x y : ℝ) :=
  gain (1+v) H x / (H-(1+v)) + gain (1-v) H y / (H-(1-v))

theorem G_nn (hv : 0 ≤ v) (hh : 1+v < H) (x y : ℝ) : 0 ≤ G v H x y :=
  add_nonneg (div_nonneg (le_max_right _ _) (by linarith)) (div_nonneg (le_max_right _ _) (by linarith))

theorem gain_large (ha : 1/2 ≤ A) (hh : 3/2 ≤ H) (hah : A < H) (hx : H ≤ x) :
    152/100 ≤ gain A H x / (H-A) := by
  have cn := convexOn_rpow (show 1 ≤ p by norm_num [p])
  have he : (152:ℝ)/100 ≤ ((3/2:ℝ)^p-(1/2:ℝ)^p)/(3/2-1/2) := by
    rw [powp (by norm_num : (0:ℝ) ≤ 3/2), powp (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [threeHalf_lo,half_hi]
  have e := cn.secant_mono (a := 1/2) (x := 3/2) (y := H)
    (by norm_num) (by norm_num) (by simp; linarith) (by norm_num) (by linarith) hh
  have e' := cn.secant_mono (a := H) (x := 1/2) (y := A)
    (by simp; linarith) (by norm_num) (by simp; linarith) (by linarith) hah.ne ha
  change ((1/2:ℝ)^p-H^p)/(1/2-H) ≤ (A^p-H^p)/(A-H) at e'
  rw [← neg_div_neg_eq, neg_sub, neg_sub, ← neg_div_neg_eq (A^p-H^p), neg_sub, neg_sub] at e'
  unfold gain
  rw [min_eq_left hx]
  exact ((he.trans e).trans e').trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hah.le))

theorem G_large (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hh : 3/2 ≤ H)
    (hah : 1+v < H) (big : H ≤ x ∨ H ≤ y) : 152/100 ≤ G v H x y := by
  unfold G
  rcases big with big|big
  · exact (gain_large (by linarith) hh hah big).trans
      (le_add_of_nonneg_right (div_nonneg (le_max_right _ _) (by linarith)))
  · exact (gain_large (by linarith) hh (by linarith : 1-v < H) big).trans
      (le_add_of_nonneg_left (div_nonneg (le_max_right _ _) (by linarith)))

theorem gain_small (ha : 0 < A) (hh : A < H) (hh' : H ≤ 2) (hx : x ≤ H) :
    A*x^p-A^q ≤ gain A H x / (H-A) := by
  rw [powq ha.le, mul_comm (A^p), ← mul_sub]
  have e : A*(H-A) ≤ 1 := by nlinarith [sq_nonneg (A-1)]
  have hg : 0 ≤ gain A H x := le_max_right _ _
  have h₀ : x^p-A^p ≤ gain A H x := by unfold gain; rw [min_eq_right hx]; exact le_max_left _ _
  apply le_trans (mul_le_mul_of_nonneg_left h₀ ha.le)
  rw [le_div_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right e hg]

theorem weighted_amgm (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < Z) (hzz : Z*Z=x*y) :
    2*(1-54/100*v^2)*Z^p ≤ (1+v)*x^p+(1-v)*y^p := by
  have hv2 : v^2 ≤ 1/4 := by nlinarith
  have es : (1-54/100*v^2)^2 ≤ (1+v)*(1-v) := by
    linarith only [mul_le_mul_of_nonneg_left hv2 (sq_nonneg v),sq_nonneg v]
  have ez : Z^p * Z^p = x^p*y^p := by
    rw [← Real.mul_rpow hz.le hz.le, hzz, Real.mul_rpow hx.le hy.le]
  have ez' := mul_le_mul_of_nonneg_right es
    (mul_nonneg (Real.rpow_nonneg hz.le p) (Real.rpow_nonneg hz.le p))
  rw [ez] at ez'
  have ep : 0 ≤ 1-v := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (Z^p), ez]
  linarith only [ez',sq_nonneg ((1+v)*x^p-(1-v)*y^p)]

theorem G_small (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hh : 1+v < H) (hh' : H ≤ 2)
    (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ H) (hy' : y ≤ H)
    (hz : 0 < Z) (hzz : Z*Z=x*y) (hz' : Z ≤ 2) :
    2*(Z^p-1)-(324/100+q*p)*v^2 ≤ G v H x y := by
  have ep : Z^p ≤ 3 := by
    apply (Real.rpow_le_rpow hz.le hz' p_pos.le).trans
    rw [powp (by norm_num)]
    linarith only [two_hi]
  unfold G
  linarith only [gain_small (by linarith) hh hh' hx',
    gain_small (by linarith) (by linarith : 1-v < H) hh' hy',
    q_upper hv (by linarith),weighted_amgm hv hv' hx hy hz hzz,
    mul_le_mul_of_nonneg_right ep (sq_nonneg v)]

end
end MajorityLower
