import MajorityLower.Payments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Comparing rational powers. The kernel checks the integer comparisons.
No floating point constants or native evaluation are trusted. -/
namespace MajorityLower
noncomputable section

theorem ratPower (a b c d m k : ℕ) (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (h : c^k*b^m ≤ a^m*d^k) :
    (c:ℝ)/d ≤ ((a:ℝ)/b)^((m:ℝ)/k) := by
  have h' : ((c:ℝ)/d)^k ≤ ((a:ℝ)/b)^m := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  exact h'

theorem ratPowerUpper (a b c d m k : ℕ) (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (h : a^m*d^k ≤ c^k*b^m) :
    ((a:ℝ)/b)^((m:ℝ)/k) ≤ (c:ℝ)/d := by
  have h' : ((a:ℝ)/b)^m ≤ ((c:ℝ)/d)^k := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  exact h'

theorem bern {t e : ℝ} (ht : 0 ≤ t) (he : 1 ≤ e) : 1+e*(t-1) ≤ t^e := by
  have z := one_add_mul_self_le_rpow_one_add (show -(1:ℝ) ≤ t-1 by linarith) he
  rwa [add_sub_cancel] at z

/-- A homogeneous Young inequality from one exact closed comparison. -/
theorem youngCert {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cert : a/(r*b) ≤ (p*a/(r*c))^p) {x : ℝ} (hx : 0 ≤ x) :
    c*x ≤ a+b*x^p := by
  have hr := r_pos
  have hp := p_pos
  let t := p*a/(r*c)
  have ht : 0 < t := by unfold t; positivity
  have e := mul_le_mul_of_nonneg_left (bern (div_nonneg hx ht.le)
    (show (1:ℝ) ≤ p by norm_num [p])) (show 0 ≤ a/(r*b) by positivity)
  have z := e.trans (mul_le_mul_of_nonneg_right cert (Real.rpow_nonneg (div_nonneg hx ht.le) _))
  change _ ≤ t^p*(x/t)^p at z
  rw [← Real.mul_rpow ht.le (by positivity), mul_div_cancel₀ _ ht.ne'] at z
  unfold t at z
  field_simp at z
  norm_num [p,r] at z ⊢
  linarith

set_option exponentiation.threshold 100000

theorem minAl_young {x : ℝ} (hx : 0 ≤ x) :
    (38256593/20000000) * x ≤ (1/1) + (1/1) * x^p := by
  refine youngCert (by norm_num) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 617140000000 415351830201 20000 10857 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [r]
  · congr 1; norm_num [p,r]

theorem small_young {x : ℝ} (hx : 0 ≤ x) :
    (497335709/1000000000) * x ≤ (123/2500) + (7547/10000) * x^p := by
  refine youngCert (by norm_num) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 506054800000 1799857930871 3280000 27312593 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [r]
  · congr 1; norm_num [p,r]

theorem mid1_young {x : ℝ} (hx : 0 ≤ x) :
    (522335709/1000000000) * x ≤ (121/400) + (13/50) * x^p := by
  refine youngCert (by norm_num) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 848567500000 515545344783 27500 12831 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [r]
  · congr 1; norm_num [p,r]

theorem mid2_young {x : ℝ} (hx : 0 ≤ x) :
    (522335709/1000000000) * x ≤ (31/500) + (7547/10000) * x^p := by
  refine youngCert (by norm_num) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 61714000000 182935444923 12400000 81937779 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [r]
  · congr 1; norm_num [p,r]

theorem last1_young {x : ℝ} (hx : 0 ≤ x) :
    (621335709/1000000000) * x ≤ (127/250) + (13/50) * x^p := by
  refine youngCert (by norm_num) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 15675356000000 6745841792613 508000 141141 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [r]
  · congr 1; norm_num [p,r]

theorem last2_young {x : ℝ} (hx : 0 ≤ x) :
    (621335709/1000000000) * x ≤ (13/50) + (421/500) * x^p := by
  refine youngCert (by norm_num) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 8022820000000 6745841792613 2600000 4570797 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [r]
  · congr 1; norm_num [p,r]
end
end MajorityLower
