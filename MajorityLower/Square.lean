import MajorityLower.Normalize

/-! Undo the normalization and prove the dimension-free square inequality. -/
namespace MajorityLower
noncomputable section
variable {a b c A B H x y m : ℝ}

theorem scale_share (hm : 0 < m) (ha : 0 < A) (hx : 0 < x) (hy : 0 < y) :
    share (m*A) (m*x) (m*y) = m^r * share A x y := by
  unfold share extra
  simp only [Real.mul_rpow hm.le ha.le,Real.mul_rpow hm.le hx.le,
    Real.mul_rpow hm.le hy.le,powp hm.le]
  field_simp

theorem scale_gain (hm : 0 < m) (ha : 0 < A) (hh : 0 < H) (hx : 0 < x) :
    gain (m*A) (m*H) (m*x) = m^p * gain A H x := by
  unfold gain
  rw [← mul_min_of_nonneg _ _ hm.le, Real.mul_rpow hm.le (le_min hh.le hx.le),
    Real.mul_rpow hm.le ha.le, mul_max_of_nonneg _ _ (Real.rpow_nonneg hm.le p),
    mul_zero, mul_sub]

theorem scale_bonus (hm : 0 < m) (ha : 0 < A) (hb : 0 < B) (c : ℝ) :
    bonus (m*A) (m*B) (m*c) = m^r * bonus A B c := by
  unfold bonus
  rw [mul_left_comm (3:ℝ) m B, mul_left_comm (3:ℝ) m A]
  simp only [mul_le_mul_iff_right₀ hm]
  split
  · rw [Real.mul_rpow hm.le hb.le, Real.mul_rpow hm.le ha.le, Real.rpow_sub_one hm.ne']
    field_simp
  · rw [mul_zero]

theorem scale_covered (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hH : 0 < H) (hx : 0 < x) (hy : 0 < y)
    (e : covered a b c A B H x y) :
    covered (m*a) (m*b) (m*c) (m*A) (m*B) (m*H) (m*x) (m*y) := by
  unfold covered at e ⊢
  rw [scale_share hm hB hx hy,scale_share hm hA hy hx,scale_gain hm hA hH hx,
    scale_gain hm hB hH hy,scale_bonus hm hA hB,Real.mul_rpow hm.le hH.le,
    Real.mul_rpow hm.le hA.le,Real.mul_rpow hm.le hB.le]
  convert mul_le_mul_of_nonneg_left e (Real.rpow_nonneg hm.le q) using 1
  · ring
  · rw [powq hm.le,powp hm.le]; field_simp

theorem ordered_square (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hab : b ≤ a) :
    covered a b c (a+c) (b+c) (a+b+c) x y := by
  let m := (a+b+2*c)/2
  let v := (a-b)/2/m
  let t := c/m
  have hm : 0 < m := by unfold m; positivity
  have hv : 0 ≤ v := div_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num)) hm.le
  have ht : 0 ≤ t := div_nonneg hc hm.le
  have hv' : m*v = (a-b)/2 := mul_div_cancel₀ _ hm.ne'
  have ht' : m*t = c := mul_div_cancel₀ _ hm.ne'
  have hm' : 2*m=a+b+2*c := by unfold m; ring
  have hvt : v < 1-t := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hv',ht',hm',hb]
  have hx' := div_pos hx hm
  have hy' := div_pos hy hm
  have hsc := scale_covered hm (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hx' hy' (normalized hv ht hvt hx' hy')
  rw [show m*(1+v-t)=a by linarith only [hv',ht',hm'],
    show m*(1-v-t)=b by linarith only [hv',ht',hm'], ht',
    show m*(1+v)=a+c by linarith only [hv',hm'],
    show m*(1-v)=b+c by linarith only [hv',hm'],
    show m*(2-t)=a+b+c by linarith only [ht',hm'],mul_div_cancel₀ _ hm.ne',
    mul_div_cancel₀ _ hm.ne'] at hsc
  exact hsc

theorem swap_covered (e : covered b a c B A H y x) : covered a b c A B H x y := by
  have hb : bonus B A c = bonus A B c := by
    unfold bonus
    simp only [and_comm,add_comm (A^(r-1))]
  unfold covered at e ⊢
  rw [hb] at e
  linarith only [e]

theorem squareLaw : SquareLaw := by
  intro a b c x y ha hb hc hx hy
  change covered a b c (a+c) (b+c) (a+b+c) x y
  rcases le_total b a with hab|hab
  · exact ordered_square ha hb hc hx hy hab
  · apply swap_covered
    rw [add_comm a b]
    exact ordered_square hb ha hc hy hx hab

end
end MajorityLower
