import MajorityLower.Gain

/-! Combining the two side shares and the gain. The correction for shared
flips is kept separate until the comparison with the deficit. -/
namespace MajorityLower
noncomputable section
variable {x y v H : ℝ}

def total (v H x y : ℝ) :=
  share (1-v) x y + share (1+v) y x + θ*G v H x y

theorem shares_eq (v : ℝ) (hx : 0 < x) (hy : 0 < y) :
    share (1-v) x y + share (1+v) y x =
    (1-w)*((1-u)*((1-v)^p/x+(1+v)^p/y)+(x^q+y^q)/(x*y))+2*w*al*symP r v := by
  unfold share
  rw [extra_symm y x, powq hx.le, powq hy.le, powp hx.le, powp hy.le]
  unfold extra symP
  rw [powp hx.le, powp hy.le]
  field_simp
  ring

theorem payment (hv : 0 ≤ v) (hv' : v < 1) (hx : 0 < x) (hy : 0 < y) (H : ℝ) :
    let J := pm k x y
    let F := pm h (1+v) (1-v)
    ∃ Z : ℝ, 0 < Z ∧ Z*Z=x*y ∧ Z ≤ J ∧
      (1-w)*((1-u)*(2*F^p/J)+(2*J^r+4*u*(J^p-Z^p)/J))+2*w*al*symP r v + θ*G v H x y
        ≤ total v H x y := by
  obtain ⟨Z,hz,hzz,hz',he⟩ := asymmetry hx hy
  refine ⟨Z,hz,hzz,hz',?_⟩
  unfold total
  rw [shares_eq v hx hy]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left
      (holder_pair (by linarith) (by linarith) hx hy) u_le) he) w_le) le_rfl) le_rfl

theorem rough_payment {d : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hx : 0 < x) (hy : 0 < y)
    (H : ℝ) (hd : 1-d*v^2 ≤ symP r v) :
    2*(1-w)*(190231/100000)*(1+106/1000*v^2)+2*w*al*(1-d*v^2)+θ*G v H x y
      ≤ total v H x y := by
  obtain ⟨Z,hz,_,hz',he⟩ := payment hv hv' hx hy H
  have hj := pm_pos k hx hy
  have hf := pm_pos h (by linarith : 0 < 1+v) (by linarith : 0 < 1-v)
  have er := rough_mean hf hj
  have ef := Fr_floor hv hv'
  have ez : 0 ≤ 4*u*((pm k x y)^p-Z^p)/pm k x y :=
    div_nonneg (mul_nonneg (by norm_num [u])
      (sub_nonneg.mpr (Real.rpow_le_rpow hz.le hz' p_pos.le))) hj.le
  unfold w u al at *
  simp only [div_eq_mul_inv _ (pm k x y)] at he er ez
  linarith only [ez,he,er,ef,hd]

theorem payment_high (hv : 0 ≤ v) (hv' : v < 1) (hh : 1+v < H)
    (hx : 0 < x) (hy : 0 < y) :
    rho^2*(K-1/10) ≤ total v H x y := by
  have e := rough_payment hv hv' hx hy H (r_all hv hv'.le)
  have eg := mul_nonneg θ_nn (G_nn hv hh x y)
  unfold w al rho K at *
  linarith only [e,eg,sq_nonneg v]

theorem payment_uneven (hv : 1/2 ≤ v) (hv' : v < 1) (hh : 1+v < H)
    (hx : 0 < x) (hy : 0 < y) :
    rho^2*K ≤ total v H x y := by
  have h0 : 0 ≤ v := by linarith
  have eg := mul_nonneg θ_nn (G_nn h0 hh x y)
  rcases le_total v (4/5) with hl|hl
  · have e := rough_payment h0 hv' hx hy H (r_mid h0 hl)
    unfold w al rho K at *
    linarith only [e,eg,show 1/4 ≤ v^2 by nlinarith]
  · have e := rough_payment h0 hv' hx hy H (r_all h0 hv'.le)
    unfold w al rho K at *
    linarith only [e,eg,show 16/25 ≤ v^2 by nlinarith]

theorem payment_cap (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hh : 1+v < H)
    (hh' : 3/2 ≤ H) (hx : 0 < x) (hy : 0 < y) (big : H ≤ x ∨ H ≤ y) :
    rho^2*K ≤ total v H x y := by
  have e := rough_payment hv (by linarith) hx hy H (r_half hv hv')
  have eg := G_large hv hv' hh' hh big
  unfold θ w u al rho K at *
  linarith only [e,eg,sq_nonneg v]

theorem payment_small (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hh : 1+v < H)
    (hh' : H ≤ 2) (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ H) (hy' : y ≤ H) :
    rho^2*K ≤ total v H x y := by
  let J := pm k x y
  have hj : 0 < J := pm_pos k hx hy
  have hj' : J ≤ 2 := pm_le k_pos hx hy (hx'.trans hh') (hy'.trans hh')
  obtain ⟨Z,hz,hzz,hz',he⟩ := payment hv (by linarith) hx hy H
  have eg := G_small hv hv' hh hh' hx hy hx' hy' hz hzz (hz'.trans hj')
  have ez : 2*u*(J^p-Z^p) ≤ 4*u*(J^p-Z^p)/J := by
    rw [le_div_iff₀ hj]
    have hu : 0 ≤ u := by norm_num [u]
    have ep : 0 ≤ J^p-Z^p := sub_nonneg.mpr (Real.rpow_le_rpow hz.le hz' p_pos.le)
    linarith only [mul_le_mul_of_nonneg_left hj' (mul_nonneg hu ep)]
  have ef : 2/J+28/100*(p/h)*v^2 ≤ 2*(pm h (1+v) (1-v))^p/J := by
    rw [le_div_iff₀ hj, add_mul, div_mul_cancel₀ _ hj.ne']
    linarith only [Fp_floor hv (by linarith),mul_le_mul_of_nonneg_left hj'
      (mul_nonneg (div_nonneg p_pos.le h_pos.le) (sq_nonneg v))]
  have er := r_half hv hv'
  have em := final_mean hj
  unfold J at *
  unfold θ w al h u p q at *
  simp only [div_eq_mul_inv _ (pm k x y)] at he ef ez em
  linarith only [he,eg,ez,ef,er,em,sq_nonneg v]

theorem payment_low (hv : 0 ≤ v) (hh : 1+v < H) (hh' : 3/2 ≤ H) (hh'' : H ≤ 2)
    (hx : 0 < x) (hy : 0 < y) :
    rho^2*K ≤ total v H x y := by
  rcases le_total v (1/2) with hv'|hv'
  · by_cases big : H ≤ x ∨ H ≤ y
    · exact payment_cap hv hv' hh hh' hx hy big
    · push Not at big
      exact payment_small hv hv' hh hh'' hx hy big.1.le big.2.le
  · exact payment_uneven hv' (by linarith) hh hx hy

end
end MajorityLower
