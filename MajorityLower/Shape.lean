import MajorityLower.Numbers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Real-variable comparison lemmas for the symmetric powers. -/
namespace MajorityLower
noncomputable section
open Set
variable {f g h : ℝ → ℝ} {a b v : ℝ}

/-- Mean value comparison, with derivatives at the endpoints too. -/
theorem inc (hab : a ≤ b) (df : ∀ x, a ≤ x → x ≤ b → HasDerivAt f (g x) x)
    (hg : ∀ x, a ≤ x → x ≤ b → 0 ≤ g x) : f a ≤ f b := by
  rcases hab.eq_or_lt with e|e
  · rw [e]
  obtain ⟨x, ⟨hx, hy⟩, he⟩ := exists_hasDerivAt_eq_slope f g e
    (fun x hx => (df x hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => df x hx.1.le hx.2.le)
  rw [eq_div_iff (by linarith : b-a ≠ 0)] at he
  exact sub_nonneg.mp (he ▸ mul_nonneg (hg _ hx.le hy.le) (sub_nonneg.mpr hab) :
    0 ≤ f b - f a)

theorem inc₂ (hv : 0 ≤ v) (df : ∀ x, 0 ≤ x → x ≤ v → HasDerivAt f (g x) x)
    (dg : ∀ x, 0 ≤ x → x ≤ v → HasDerivAt g (h x) x)
    (g0 : 0 ≤ g 0) (hh : ∀ x, 0 ≤ x → x ≤ v → 0 ≤ h x) : f 0 ≤ f v :=
  inc hv df fun _ hx hxv => g0.trans (inc hx
    (fun _ hy hyx => dg _ hy (hyx.trans hxv)) (fun _ hy hyx => hh _ hy (hyx.trans hxv)))

/-- If f'(0) = 0 and f'' is decreasing, a minimum lies at an endpoint.
The derivative at b is unnecessary, which allows fractional powers at zero. -/
theorem endMin (ha : 0 ≤ a) (hav : a ≤ v) (hvb : v ≤ b)
    (fc : Continuous f) (df : ∀ x, 0 ≤ x → x < b → HasDerivAt f (g x) x)
    (dg : ∀ x, 0 ≤ x → x < b → HasDerivAt g (h x) x)
    (g0 : g 0 = 0) (hh : ∀ x y, 0 ≤ x → x ≤ y → y < b → h y ≤ h x) :
    min (f a) (f b) ≤ f v := by
  by_contra! bad
  have ⟨hla,hlb⟩ := lt_min_iff.mp bad
  have h₁ : a < v := hav.lt_of_ne (by rintro rfl; exact lt_irrefl _ hla)
  have h₂ : v < b := hvb.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlb)
  obtain ⟨s, ⟨hs, hs'⟩, es⟩ := exists_hasDerivAt_eq_slope f g h₁ fc.continuousOn
    (fun x hx => df _ (ha.trans hx.1.le) (hx.2.trans h₂))
  obtain ⟨t, ⟨ht, ht'⟩, et⟩ := exists_hasDerivAt_eq_slope f g h₂ fc.continuousOn
    (fun x hx => df _ ((ha.trans hav).trans hx.1.le) hx.2)
  have gs : g s < 0 := es.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hla) (sub_pos.mpr h₁))
  have gt : 0 < g t := et.symm ▸ div_pos (sub_pos.mpr hlb) (sub_pos.mpr h₂)
  have hs0 := ha.trans_lt hs
  have hs2 := hs'.trans ht
  have gc : ContinuousOn g (Icc 0 t) :=
    fun x hx => (dg _ hx.1 (hx.2.trans_lt ht')).continuousAt.continuousWithinAt
  obtain ⟨u, ⟨hu, hu'⟩, eu⟩ := exists_hasDerivAt_eq_slope g h hs0
    (gc.mono (Icc_subset_Icc le_rfl hs2.le)) (fun x hx => dg x hx.1.le (by linarith [hx.2]))
  obtain ⟨w, ⟨hw, hw'⟩, ew⟩ := exists_hasDerivAt_eq_slope g h hs2
    (gc.mono (Icc_subset_Icc hs0.le le_rfl)) (fun x hx => dg x (hs0.trans hx.1).le (hx.2.trans ht'))
  have hl := hh u w hu.le (hu'.trans hw).le (hw'.trans ht')
  rw [eu, ew, g0, sub_zero, sub_zero] at hl
  exact (not_lt.mpr hl) ((div_neg_of_neg_of_pos gs hs0).trans
    (div_pos (by linarith) (by linarith)))

def symP (d x : ℝ) := ((1+x)^d+(1-x)^d)/2
def symD (d x : ℝ) := d*((1+x)^(d-1)-(1-x)^(d-1))/2

@[simp] theorem symP_zero (d : ℝ) : symP d 0 = 1 := by norm_num [symP]
@[simp] theorem symD_zero (d : ℝ) : symD d 0 = 0 := by simp [symD]

theorem dsymP (d : ℝ) (hx : 0 ≤ v) (hy : v < 1) :
    HasDerivAt (symP d) (symD d v) v := by
  have h₁ := ((hasDerivAt_id' v).const_add 1).rpow_const (p := d) (.inl (by dsimp; linarith))
  have h₂ := ((hasDerivAt_id' v).const_sub 1).rpow_const (p := d) (.inl (by dsimp; linarith))
  convert (h₁.add h₂).div_const 2 using 1
  · rfl
  unfold symD; ring

theorem dsymD (d : ℝ) (hx : 0 ≤ v) (hy : v < 1) :
    HasDerivAt (symD d) (d*(d-1)*symP (d-2) v) v := by
  have h₁ := ((hasDerivAt_id' v).const_add 1).rpow_const (p := d-1) (.inl (by dsimp; linarith))
  have h₂ := ((hasDerivAt_id' v).const_sub 1).rpow_const (p := d-1) (.inl (by dsimp; linarith))
  convert ((h₁.sub h₂).const_mul d).div_const 2 using 1
  · rfl
  unfold symP; rw [show d-1-1=d-2 by ring]; ring

theorem symP_neg {d : ℝ} (hd : d ≤ 0) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    symP d a ≤ symP d b := by
  apply inc hab (fun x hx hy => dsymP d (ha.trans hx) (hy.trans_lt hb))
  intro x hx hy
  unfold symD
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)))) (by norm_num)

theorem symP_r (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) : symP r b ≤ symP r a := by
  have h := inc (f := fun x => -symP r x) (g := fun x => -symD r x) hab
    (fun x hx hy => (dsymP r (ha.trans hx) (hy.trans_lt hb)).neg)
  refine neg_le_neg_iff.mp (h ?_)
  intro x hx hy
  unfold symD
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos r_pos.le (sub_nonpos.mpr
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num [r])))) (by norm_num))

theorem sym_endpoint {d C L : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hav : a ≤ v) (hvb : v ≤ b)
    (hb : b ≤ 1) (hh : ∀ x y, 0 ≤ x → x ≤ y → y < 1 →
      d*(d-1)*symP (d-2) y ≤ d*(d-1)*symP (d-2) x)
    (e₁ : L ≤ symP d a-C*a^2) (e₂ : L ≤ symP d b-C*b^2) : L ≤ symP d v-C*v^2 := by
  refine (le_min e₁ e₂).trans (endMin (f := fun x => symP d x-C*x^2)
    (g := fun x => symD d x-C*(2*x)) (h := fun x => d*(d-1)*symP (d-2) x-C*2)
    ha hav hvb ?_ ?_ ?_ (by simp) ?_)
  · unfold symP
    exact (((Real.continuous_rpow_const hd).comp (continuous_const.add continuous_id')).add
      ((Real.continuous_rpow_const hd).comp (continuous_const.sub continuous_id'))).div_const 2
      |>.sub (continuous_const.mul (continuous_id'.pow 2))
  · intro x hx hy
    convert (dsymP d hx (hy.trans_le hb)).sub (((hasDerivAt_id' x).pow 2).const_mul C) using 1
    simp
  · intro x hx hy
    convert (dsymD d hx (hy.trans_le hb)).sub
      (((hasDerivAt_id' x).const_mul 2).const_mul C) using 1
    simp
  · exact fun x y hx hxy hy => sub_le_sub (hh x y hx hxy (hy.trans_le hb)) le_rfl
end
end MajorityLower
