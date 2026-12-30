import MajorityLower.Estimates

/-! Two comparisons of power means. In logarithmic coordinates the second
derivative of log(cosh(s)) is 1/cosh(s)^2. This avoids dividing by s at 0. -/
namespace MajorityLower
noncomputable section
open Real
variable {A B x y : ℝ}

theorem holder_point (hx : 0 < x) (hy : 0 < y) :
    y^k + p/h*(x^h-y^k) ≤ x^p/y := by
  have hp := bern (by positivity : 0 ≤ x^h/y^k) (show 1 ≤ p/h by norm_num [p,h])
  rw [div_rpow (by positivity) (by positivity), ← rpow_mul hx.le, ← rpow_mul hy.le,
    show h*(p/h) = p by norm_num [p,h], show k*(p/h) = k+1 by norm_num [p,h,k],
    rpow_add hy, rpow_one] at hp
  have hk := rpow_pos_of_pos hy k
  field_simp at hp ⊢
  linarith only [hp]

theorem holder_pair (ha : 0 < A) (hb : 0 < B) (hx : 0 < x) (hy : 0 < y) :
    2*(pm h A B)^p/pm k x y ≤ B^p/x + A^p/y := by
  let F := pm h A B
  let J := pm k x y
  have hf : 0 < F := pm_pos h ha hb
  have hj : 0 < J := pm_pos k hx hy
  have hf' : F^h = (A^h+B^h)/2 := pm_pow h_pos ha hb
  have hj' : J^k = (x^k+y^k)/2 := pm_pow k_pos hx hy
  have pair (a z : ℝ) (ha' : 0 < a) (hz : 0 < z) :
      z^k/J^k+p/h*(a^h/F^h-z^k/J^k) ≤ (a^p/z)*(J/F^p) := by
    have hp := holder_point (div_pos ha' hf) (div_pos hz hj)
    rw [div_rpow hz.le hj.le, div_rpow ha'.le hf.le, div_rpow ha'.le hf.le] at hp
    exact hp.trans_eq (by rw [div_div_eq_mul_div]; ring)
  have sf : A^h/F^h + B^h/F^h = 2 := by
    rw [← add_div, ← show 2*F^h=A^h+B^h by linarith]
    exact mul_div_cancel_right₀ _ (rpow_pos_of_pos hf _).ne'
  have sj : x^k/J^k + y^k/J^k = 2 := by
    rw [← add_div, ← show 2*J^k=x^k+y^k by linarith]
    exact mul_div_cancel_right₀ _ (rpow_pos_of_pos hj _).ne'
  have e : 2 ≤ (B^p/x + A^p/y)*(J/F^p) := by
    linarith only [pair B x hb hx, pair A y ha hy, congrArg (fun z => p/h*z) sf,
      congrArg (fun z => p/h*z) sj, sj]
  rw [← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos hf _)] at e
  exact (div_le_iff₀ hj).mpr e

theorem dlogcosh (a t : ℝ) :
    HasDerivAt (fun z => log (cosh (a*z))) (a*(sinh (a*t)/cosh (a*t))) t := by
  convert ((hasDerivAt_cosh (a*t)).comp t ((hasDerivAt_id' t).const_mul a)).log
    (cosh_pos _).ne' using 1
  · rfl
  · simp only [Function.comp_apply]; ring

theorem dtanh (a t : ℝ) :
    HasDerivAt (fun z => sinh (a*z)/cosh (a*z)) (a/cosh (a*t)^2) t := by
  have e := ((hasDerivAt_sinh (a*t)).div (hasDerivAt_cosh (a*t)) (cosh_pos _).ne').comp
    t ((hasDerivAt_id' t).const_mul a)
  convert e using 1
  · rfl
  · rw [← sq, ← sq, cosh_sq_sub_sinh_sq]; ring

theorem cosh_scale_pos {t : ℝ} (ht : 0 ≤ t) :
    q^2*log (cosh (k*t)) ≤ k^2*log (cosh (q*t)) := by
  have e := inc₂ (f := fun z => k^2*log (cosh (q*z))-q^2*log (cosh (k*z)))
    (g := fun z => k^2*(q*(sinh (q*z)/cosh (q*z)))-q^2*(k*(sinh (k*z)/cosh (k*z))))
    (h := fun z => k^2*(q*(q/cosh (q*z)^2))-q^2*(k*(k/cosh (k*z)^2))) ht
    (fun z _ _ => ((dlogcosh q z).const_mul (k^2)).sub ((dlogcosh k z).const_mul (q^2)))
    (fun z _ _ => (((dtanh q z).const_mul q).const_mul (k^2)).sub
      (((dtanh k z).const_mul k).const_mul (q^2))) (by simp) (by
      intro z hz _
      have he := cosh_strictMonoOn.monotoneOn (show q*z ∈ Set.Ici 0 from mul_nonneg q_pos.le hz)
        (show k*z ∈ Set.Ici 0 from mul_nonneg k_pos.le hz)
        (mul_le_mul_of_nonneg_right (by norm_num [q,k]) hz)
      have hp := cosh_pos (q*z)
      have hk := cosh_pos (k*z)
      rw [sub_nonneg]
      field_simp
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2) (by positivity))
  simpa [sub_nonneg] using e

theorem cosh_scale (t : ℝ) : q^2*log (cosh (k*t)) ≤ k^2*log (cosh (q*t)) := by
  rcases le_total 0 t with ht|ht
  · exact cosh_scale_pos ht
  simpa using cosh_scale_pos (neg_nonneg.mpr ht)
end
end MajorityLower
