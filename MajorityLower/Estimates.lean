import MajorityLower.Deficit

/-! Bounds for power means on the normalized top degrees. -/
namespace MajorityLower
noncomputable section
variable {v x y d : ℝ}

def pm (d x y : ℝ) := ((x^d+y^d)/2)^(d⁻¹)

theorem pm_pos (d : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < pm d x y := by
  unfold pm; positivity

theorem pm_pow (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    (pm d x y)^d = (x^d+y^d)/2 := Real.rpow_inv_rpow (by positivity) hd.ne'

theorem pm_le {m : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ m) (hy' : y ≤ m) :
    pm d x y ≤ m := by
  have h₁ := Real.rpow_le_rpow hx.le hx' hd.le
  have h₂ := Real.rpow_le_rpow hy.le hy' hd.le
  exact (Real.rpow_le_rpow (by positivity : 0 ≤ (x^d+y^d)/2)
    (show (x^d+y^d)/2 ≤ m^d by linarith) (inv_pos.mpr hd).le).trans_eq
      (Real.rpow_rpow_inv (hx.le.trans hx') hd.ne')

theorem r_floor {b C : ℝ} (hv : 0 ≤ v) (hb : v ≤ b) (hb' : b ≤ 1)
    (eb : 1-C*b^2 ≤ symP r b) : 1-C*v^2 ≤ symP r v := by
  have e := sym_endpoint r_pos.le le_rfl hv hb hb' (C := -C) (L := 1) (by
    intro x y hx hxy hy
    exact mul_le_mul_of_nonpos_left (symP_neg (by norm_num [r]) hx hxy hy) (by norm_num [r]))
    (by simp) (by linarith only [eb])
  linarith only [e]

theorem r_half (hv : 0 ≤ v) (hb : v ≤ 1/2) :
    1-135/1000*v^2 ≤ symP r v := by
  refine r_floor hv hb (by norm_num) ?_
  unfold symP
  rw [show (1:ℝ)+1/2=3/2 by ring, show (1:ℝ)-1/2=1/2 by ring]
  linarith only [threeHalf_lo, half_lo]

theorem r_mid (hv : 0 ≤ v) (hb : v ≤ 4/5) :
    1-162/1000*v^2 ≤ symP r v := by
  refine r_floor hv hb (by norm_num) ?_
  unfold symP
  rw [show (1:ℝ)+4/5=9/5 by ring, show (1:ℝ)-4/5=1/5 by ring]
  linarith only [nineFifth_lo, fifth_lo]

theorem r_all (hv : 0 ≤ v) (hb : v ≤ 1) :
    1-272/1000*v^2 ≤ symP r v := by
  refine r_floor hv hb le_rfl ?_
  unfold symP
  rw [one_add_one_eq_two, sub_self, Real.zero_rpow r_pos.ne']
  linarith only [two_lo]

theorem quartic {c A B : ℝ} (hv : 0 ≤ v) (hb : v < 1)
    (e : ∀ x, 0 ≤ x → x ≤ v → 2*A+12*B*x^2 ≤ c*(d*(d-1)*symP (d-2) x)) :
    c+A*v^2+B*v^4 ≤ c*symP d v := by
  have z := inc₂ (f := fun x => c*symP d x-A*x^2-B*x^4)
    (g := fun x => c*symD d x-2*A*x-4*B*x^3)
    (h := fun x => c*(d*(d-1)*symP (d-2) x)-2*A-12*B*x^2) hv
  specialize z (by
    intro x hx hy
    have i := hasDerivAt_id' x
    convert (((dsymP d hx (hy.trans_lt hb)).const_mul c).sub
      ((i.pow 2).const_mul A)).sub ((i.pow 4).const_mul B) using 1
    push_cast; ring) (by
    intro x hx hy
    have i := hasDerivAt_id' x
    convert (((dsymD d hx (hy.trans_lt hb)).const_mul c).sub
      (i.const_mul (2*A))).sub ((i.pow 3).const_mul (4*B)) using 1
    push_cast; ring) (by simp) (fun x hx hy => by linarith only [e x hx hy])
  rw [symP_zero] at z; linarith only [z]

theorem q_upper (hv : 0 ≤ v) (hb : v < 1) :
    (1+v)^q+(1-v)^q ≤ 2+q*p*v^2 := by
  have z := quartic (d := q) (c := -1) (A := -q*p/2) (B := 0) hv hb (by
    intro x hx hy
    have hx' := q_dec 0 x le_rfl hx (hy.trans_lt hb)
    rw [symP_zero] at hx'
    rw [q_eq] at hx' ⊢
    linarith only [hx'])
  unfold symP at z; linarith only [z]

theorem h_floor (hv : 0 ≤ v) (hb : v < 1) :
    1+28/100*v^2+224/10000*v^4 ≤ symP h v := by
  have z := quartic (d := h) (c := 1) (A := 28/100) (B := 224/10000) hv hb (by
    intro x hx hy
    have j := quartic (d := h-2) (c := 1) (A := 48/100) (B := 0) hx (hy.trans_lt hb) (by
      intro y hy' hxy
      have e := symP_neg (d := h-2-2) (by norm_num [h]) le_rfl hy' ((hxy.trans hy).trans_lt hb)
      rw [symP_zero] at e
      unfold h at e ⊢
      linarith only [e])
    unfold h at j ⊢; linarith only [j])
  simpa using z

theorem taylor_lower {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : 0 ≤ z) :
    1+s*z-s*(1-s)/2*z^2 ≤ (1+z)^s := by
  have e := inc₂ (f := fun x => (1+x)^s-s*x+s*(1-s)/2*x^2)
    (g := fun x => s*(1+x)^(s-1)-s+s*(1-s)*x)
    (h := fun x => s*(s-1)*(1+x)^(s-2)+s*(1-s)) hz
  specialize e (by
    intro x hx _
    have i := hasDerivAt_id' x
    convert (((i.const_add 1).rpow_const (p := s) (.inl (by dsimp; linarith))).sub
      (i.const_mul s)).add ((i.pow 2).const_mul (s*(1-s)/2)) using 1
    push_cast; ring) (by
    intro x hx _
    have i := hasDerivAt_id' x
    convert (((((i.const_add 1).rpow_const (p := s-1) (.inl (by dsimp; linarith))).const_mul s).sub_const s).add (i.const_mul (s*(1-s)))) using 1
    rw [show s-1-1=s-2 by ring]; ring) (by simp) (by
    intro x hx _
    have he := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1+x by linarith)
      (show s-2 ≤ 0 by linarith)
    linarith only [mul_le_mul_of_nonpos_left he (mul_nonpos_of_nonneg_of_nonpos hs
      (show s-1 ≤ 0 by linarith))])
  rw [add_zero,Real.one_rpow] at e; linarith only [e]

theorem Fp_floor (hv : 0 ≤ v) (hb : v < 1) :
    1+28/100*(p/h)*v^2 ≤ (pm h (1+v) (1-v))^p := by
  have g := h_floor hv hb
  have z := bern (show 0 ≤ symP h v by linarith [sq_nonneg v, sq_nonneg (v^2)])
    (show 1 ≤ p/h by norm_num [p,h])
  unfold pm; rw [← Real.rpow_mul (show (0:ℝ) ≤ ((1+v)^h+(1-v)^h)/2 by
    have : 0 < 1-v := by linarith
    positivity), show h⁻¹*p=p/h by ring]
  apply le_trans _ z
  linarith only [mul_le_mul_of_nonneg_left g (div_nonneg p_pos.le h_pos.le),
    mul_nonneg (div_nonneg p_pos.le h_pos.le) (sq_nonneg (v^2))]

theorem Fr_floor (hv : 0 ≤ v) (hb : v < 1) :
    1+106/1000*v^2 ≤ (pm h (1+v) (1-v))^r := by
  let z := 28/100*v^2+224/10000*v^4
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : 1+z ≤ symP h v := by unfold z; linarith only [h_floor hv hb]
  have ht := taylor_lower (div_nonneg r_pos.le h_pos.le) (by norm_num [r,h]) hz
  change _ ≤ (symP h v ^ h⁻¹)^r
  rw [← Real.rpow_mul (by linarith : 0 ≤ symP h v), show h⁻¹*r=r/h by ring]
  apply le_trans _ (Real.rpow_le_rpow (by linarith : 0 ≤ 1+z) hh (div_nonneg r_pos.le h_pos.le))
  apply le_trans _ ht
  have h4 : v^4 ≤ v^2 := by nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1-v^2 by nlinarith)]
  have h2 : z^2 ≤ (3024/10000*v^2)^2 :=
    pow_le_pow_left₀ hz (by unfold z; linarith) 2
  unfold h r z at *
  linarith only [h2,h4,sq_nonneg v]
end
end MajorityLower
