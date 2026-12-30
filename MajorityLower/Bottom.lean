import MajorityLower.Means

/-! The bottom power excess pays for replacing the geometric mean by J. -/
namespace MajorityLower
noncomputable section
open Real
variable {J Z x y : ℝ}

theorem power_transfer (hj : 0 < J) (hz : 0 < Z) :
    J^p-Z^p ≤ J^p*(p*(log J-log Z)) := by
  have he := add_one_le_exp (log Z*p-log J*p)
  rw [Real.exp_sub, ← rpow_def_of_pos hz, ← rpow_def_of_pos hj,
    le_div_iff₀ (rpow_pos_of_pos hj p)] at he
  linarith only [he]

theorem asym_exp (hj : 0 < J) (hz : 0 < Z) {s : ℝ}
    (he : k*log J = k*log Z+log (cosh (k*s))) :
    Z ≤ J ∧ 2*J^r + 4*u*(J^p-Z^p)/J ≤ 2*Z^r*cosh (q*s) := by
  have hl := log_nonneg (one_le_cosh (k*s))
  have hjz : log Z ≤ log J := by unfold k at he hl; linarith only [he,hl]
  refine ⟨(log_le_log_iff hz hj).mp hjz, ?_⟩
  have es : 2*u*p*(log J-log Z) ≤ log (cosh (q*s))+log Z*r-log J*r := by
    have ev := cosh_scale s
    unfold k at ev he; unfold q at ev
    unfold p u r q
    linarith only [he,ev,hjz]
  have e := (add_le_add_left es 1).trans (add_one_le_exp _)
  rw [Real.exp_sub, Real.exp_add, exp_log (cosh_pos _), ← rpow_def_of_pos hz,
    ← rpow_def_of_pos hj, le_div_iff₀ (rpow_pos_of_pos hj r)] at e
  have e' := power_transfer hj hz
  rw [powp hj.le] at e' ⊢
  have ep := mul_le_mul_of_nonneg_left e' (show 0 ≤ u by norm_num [u])
  field_simp
  linarith only [ep,mul_le_mul_of_nonneg_left e hj.le]

theorem split_power (hx : 0 < x) (hy : 0 < y) (d : ℝ) :
    (x^d+y^d)/2 = exp ((log x+log y)/2*d)*cosh (d*((log x-log y)/2)) := by
  rw [cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add,
    show (log x+log y)/2*d+d*((log x-log y)/2) = log x*d by ring,
    show (log x+log y)/2*d+ -(d*((log x-log y)/2)) = log y*d by ring,
    ← rpow_def_of_pos hx, ← rpow_def_of_pos hy]

theorem asymmetry (hx : 0 < x) (hy : 0 < y) :
    ∃ Z : ℝ, 0 < Z ∧ Z*Z=x*y ∧ Z ≤ pm k x y ∧
    2*(pm k x y)^r + 4*u*((pm k x y)^p-Z^p)/pm k x y ≤ (x^q+y^q)/(x*y) := by
  let Z := exp ((log x+log y)/2)
  let s := (log x-log y)/2
  have hz : 0 < Z := exp_pos _
  have hj := pm_pos k hx hy
  have zz : Z*Z = x*y := by
    unfold Z; rw [← Real.exp_add, add_halves, Real.exp_add, exp_log hx, exp_log hy]
  have ee (d : ℝ) : (x^d+y^d)/2 = Z^d*cosh (d*s) := by
    rw [split_power hx hy, rpow_def_of_pos hz]; unfold Z s; rw [log_exp]
  have h₁ := (pm_pow k_pos hx hy).trans (ee k)
  have h₂ := congrArg log h₁
  rw [log_rpow hj,log_mul (rpow_pos_of_pos hz _).ne' (cosh_pos _).ne',log_rpow hz] at h₂
  obtain ⟨hle,ea⟩ := asym_exp hj hz h₂
  refine ⟨Z,hz,zz,hle,ea.trans_eq ?_⟩
  rw [eq_div_iff (mul_pos hx hy).ne', ← zz]
  have hq := ee q
  rw [powq hz.le, powp hz.le] at hq
  linarith only [hq]

theorem rough_mean {F : ℝ} (hf : 0 < F) (hj : 0 < J) :
    190231/100000 * F^r ≤ (1-u)*F^p/J + J^r := by
  have e := rough_young (div_nonneg hj.le hf.le)
  rw [div_rpow hj.le hf.le, powp hj.le, powp hf.le] at e
  rw [powp hf.le]
  have hr := rpow_pos_of_pos hf r
  field_simp at e ⊢
  linarith only [e]

theorem final_mean (hj : 0 < J) :
    rho^2*K ≤ 2*w*al+2*(1-w)*((1-u)/J+J^r+u*(J^p-1)) := by
  let z := J/R
  have hr := R_pos
  have hz : 0 < z := div_pos hj hr
  have hjz : J = R*z := (mul_div_cancel₀ _ hr.ne').symm
  have lower (a d : ℝ) (ha : 0 ≤ a) (hd : a ≤ R^d) :
      a*(log z*d+1) ≤ J^d := by
    rw [hjz,mul_rpow hr.le hz.le]
    exact (mul_le_mul_of_nonneg_left ((add_one_le_exp _).trans_eq (rpow_def_of_pos hz d).symm) ha).trans
      (mul_le_mul_of_nonneg_right hd (rpow_nonneg hz.le _))
  let B : ℝ := 12069993/10000000
  let C : ℝ := 265122/10000000
  have lb := lower B r (by norm_num [B]) R_lo
  have lc : C*(log z*p+1) ≤ u*J^p := by
    have e := lower (C/u) p (by norm_num [C,u]) (by
      rw [powp hr.le]; unfold C u R
      have v := R_lo; unfold R at v
      linarith only [v])
    have hu : 0 < u := by norm_num [u]
    rw [div_mul_eq_mul_div, div_le_iff₀ hu] at e
    rwa [mul_comm u]
  have la : (r*B+p*C)*(log z*(-1)+1) ≤ (1-u)/J := by
    have e := lower ((r*B+p*C)/(1-u)) (-1) (by norm_num [r,p,u,B,C]) (by
      rw [rpow_neg hr.le, rpow_one]
      norm_num [r,p,u,B,C,R])
    rw [rpow_neg hj.le,rpow_one,div_mul_eq_mul_div,div_le_iff₀ (by norm_num [u] : 0 < 1-u)] at e
    rwa [div_eq_mul_inv,mul_comm (1-u)]
  unfold B C at la; unfold B at lb; unfold C at lc
  unfold r p at la
  unfold p at lc
  unfold r at lb
  unfold w al rho K p r u at *
  linarith only [la,lb,lc]
end
end MajorityLower
