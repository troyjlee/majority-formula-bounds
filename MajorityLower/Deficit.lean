import MajorityLower.Shape
import MajorityLower.Constants

/-! Estimates for the excess of the parent power over the two child powers. -/
namespace MajorityLower
noncomputable section
variable {v t : ℝ}

theorem dq {x : ℝ} (hx : x ≤ 1) :
    HasDerivAt (fun z : ℝ => (2-z)^q) (-q*(2-x)^p) x := by
  convert ((hasDerivAt_id' x).const_sub 2).rpow_const (p := q)
    (.inl (by dsimp; linarith)) using 1
  rw [show q-1=p by rw [q_eq];ring]; ring

theorem dp {x : ℝ} (hx : x ≤ 1) :
    HasDerivAt (fun z : ℝ => (2-z)^p) (-p*(2-x)^r) x := by
  convert ((hasDerivAt_id' x).const_sub 2).rpow_const (p := p)
    (.inl (by dsimp; linarith)) using 1
  rw [show p-1=r by rw [p_eq];ring]; ring

theorem upper_t (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (2-t)^q ≤ K+2-7409/1000*t+2858/1000*t^2 := by
  have e := inc₂ (f := fun z => K+2-7409/1000*z+2858/1000*z^2-(2-z)^q)
    (g := fun z => -7409/1000+2858/1000*(2*z)+q*(2-z)^p)
    (h := fun z => 2858/1000*2-q*p*(2-z)^r) ht
  have gg : 0 ≤ -7409/1000+2858/1000*(2*0)+q*(2-0)^p := by
    rw [sub_zero, powp (by norm_num)]
    unfold q; linarith only [two_lo]
  specialize e (by
    intro x _ hx
    have i := hasDerivAt_id' x
    convert (((hasDerivAt_const x (K+2)).sub (i.const_mul (7409/1000))).add
      ((i.pow 2).const_mul (2858/1000))).sub (dq (hx.trans ht')) using 1
    push_cast; ring) (by
    intro x _ hx
    convert (((((hasDerivAt_id' x).const_mul 2).const_mul (2858/1000)).const_add
      (-7409/1000)).add ((dp (hx.trans ht')).const_mul q)) using 1
    ring) gg (by
    intro x hx hx'
    have ex := (Real.rpow_le_rpow (show 0 ≤ 2-x by linarith)
      (show 2-x ≤ 2 by linarith) r_pos.le).trans two_hi
    unfold q p; linarith only [ex])
  rw [sub_zero, powq (by norm_num : (0:ℝ) ≤ 2), powp (by norm_num : (0:ℝ) ≤ 2)] at e
  unfold K at e ⊢
  linarith only [e,two_hi]

theorem q_dec (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    q*(q-1)*symP (q-2) y ≤ q*(q-1)*symP (q-2) x := by
  rw [show q-2=r by norm_num [q,r]]
  exact mul_le_mul_of_nonneg_left (symP_r hx hxy hy) (by norm_num [q])

theorem deficit_ext {a C : ℝ} (ha : 0 ≤ a) (hav : a ≤ v) (hvb : v ≤ 1-t)
    (ht : 0 ≤ t)
    (e : (2-t)^q - 2*symP q a ≤ ((1-t)^2-a^2)*C) :
    (2-t)^q - (1+v)^q - (1-v)^q ≤ ((1-t)^2-v^2)*C := by
  have z := sym_endpoint (L := ((2-t)^q-(1-t)^2*C)/2) (C := C/2)
    q_pos.le ha hav hvb (by linarith) q_dec (by linarith only [e]) (by
      unfold symP
      rw [show 1+(1-t)=2-t by ring, show 1-(1-t)=t by ring]
      linarith only [Real.rpow_nonneg ht q])
  unfold symP at z; linarith only [z]

theorem deficit_small (hv : 0 ≤ v) (ht : 0 ≤ t) (hvt : v ≤ 1-t) :
    (2-t)^q - (1+v)^q - (1-v)^q ≤ ((1-t)^2-v^2)*(K+247/1000*t) := by
  refine deficit_ext le_rfl hv hvt ht ?_
  rw [symP_zero]
  have e := upper_t ht (by linarith)
  unfold K at e ⊢
  linarith only [e,ht,sq_nonneg t, mul_nonneg (sq_nonneg t) ht]

theorem deficit_large (hv : 1/2 ≤ v) (ht : 0 ≤ t) (hvt : v ≤ 1-t) :
    (2-t)^q - (1+v)^q - (1-v)^q ≤ ((1-t)^2-v^2)*K := by
  refine deficit_ext (by norm_num) hv hvt ht ?_
  have e := upper_t ht (by linarith)
  unfold symP
  rw [show (1:ℝ)+1/2=3/2 by ring, show (1:ℝ)-1/2=1/2 by ring,
    powq (show (0:ℝ) ≤ 3/2 by norm_num), powq (show (0:ℝ) ≤ 1/2 by norm_num),
    powp (show (0:ℝ) ≤ 3/2 by norm_num), powp (show (0:ℝ) ≤ 1/2 by norm_num)]
  unfold K at e ⊢
  linarith only [e, threeHalf_lo, half_lo, sq_nonneg (t-127/1000), sq_nonneg t, ht]

theorem deficit_high (hv : 0 ≤ v) (ht : 1/2 ≤ t) (hvt : v ≤ 1-t) :
    (2-t)^q - (1+v)^q - (1-v)^q ≤ ((1-t)^2-v^2)*(K-1/10) := by
  refine deficit_ext le_rfl hv hvt (by linarith) ?_
  rw [symP_zero]
  have e := upper_t (by linarith : 0 ≤ t) (by linarith)
  unfold K at e ⊢
  linarith only [e,ht,sq_nonneg (t-1/2)]

end
end MajorityLower
