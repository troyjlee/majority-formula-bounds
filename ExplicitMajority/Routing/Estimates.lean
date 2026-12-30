import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The exact inequalities behind the routing estimates

The error estimates of manuscript §6–9 combine variance bounds with a few exact inequalities.
They are stated here exactly; the asymptotic bookkeeping that uses them is not part of this file.

* `signed_tail_le` (§6.2, first comparison): for a pooled column pair with `u` low and `w` high
  marks, the signed marks beyond `Z` after capping both at `L₁` satisfy
  `(min(u, L₁) − min(w, L₁) − Z)^+ ≤ (u − w − Z)^+ + (w − L₁)^+`.
* `spill_le` (§9.2, the first prefix): two counts `a', b'` merged under the cap `L₂` spill at most
  `(min(a', L₂) + min(b', L₂) − L₂)^+ ≤ b' 1_{a' > L₂/2} + (b' − L₂/2)^+`.
* `tail_le_sq` (§2.3, §3.3): `(y − z)^+ ≤ (y − ȳ)²/(2z)` when `z > 0` and `z ≥ 2ȳ`; `pos_sub_le_sq`:
  `(x − h)^+ ≤ x²/(4h)` (the charged pool estimate); `sum_tail_le_sq` sums the first over columns.
* `tail_le_cube` (§7.5): `(y − z)^+ ≤ |y − ȳ|³/(z/2)²` when `z > 0` and `z ≥ 2ȳ`, the only use of a third
  moment; `sum_abs_cube_le`: a window of bounded length turns second moments into third moments,
  `Σ |x|³ ≤ B Σ x²` when every `|x| ≤ B`.
* `clip_lipschitz` (§7.3): clipping at a cap is 1-Lipschitz; `sum_abs_le_sqrt` (Cauchy–Schwarz):
  `Σ |x_c| ≤ √(N Σ x_c²)` over `N` columns.
-/

namespace ExplicitMajority

namespace Routing

open Finset

/-- **The signed tail of the first comparison** (§6.2): capping both counts at `L` adds at most the
high overflow past `L` to the signed marks beyond `Z`. -/
theorem signed_tail_le (u w L Z : ℕ) :
    max ((min u L : ℤ) - min w L - Z) 0 ≤ max ((u : ℤ) - w - Z) 0 + max ((w : ℤ) - L) 0 := by
  omega

/-- **The spill of the first prefix** (§9.2): two counts `a, b ≥ 0` merged under the cap `L ≥ 0`. -/
theorem spill_le {a b L : ℝ} (hb : 0 ≤ b) :
    max (min a L + min b L - L) 0 ≤ (if L / 2 < a then b else 0) + max (b - L / 2) 0 := by
  have h1 : min a L ≤ a := min_le_left a L
  have h2 : min a L ≤ L := min_le_right a L
  have h3 : min b L ≤ b := min_le_left b L
  have h4 : 0 ≤ max (b - L / 2) 0 := le_max_right _ _
  have h5 : b - L / 2 ≤ max (b - L / 2) 0 := le_max_left _ _
  split_ifs with h
  · exact max_le (by linarith) (by linarith)
  · push Not at h
    exact max_le (by linarith) (by linarith)

/-- `(x − h)^+ ≤ x²/(4h)` for `h > 0`. -/
theorem pos_sub_le_sq {x h : ℝ} (hh : 0 < h) : max (x - h) 0 ≤ x ^ 2 / (4 * h) := by
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 2 * h)]

/-- **The tail from a second moment**: above twice the mean (with `z > 0`),
`(y − z)^+ ≤ (y − ȳ)²/(2z)`. -/
theorem tail_le_sq {y m z : ℝ} (hz : 0 < z) (hm : 2 * m ≤ z) :
    max (y - z) 0 ≤ (y - m) ^ 2 / (2 * z) := by
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y - m - z)]

/-- Summed over columns: `Σ (y_c − z)^+ ≤ Σ (y_c − ȳ)²/(2z)`. -/
theorem sum_tail_le_sq {ι : Type*} (s : Finset ι) (y : ι → ℝ) {m z : ℝ} (hz : 0 < z)
    (hm : 2 * m ≤ z) : ∑ c ∈ s, max (y c - z) 0 ≤ (∑ c ∈ s, (y c - m) ^ 2) / (2 * z) := by
  rw [sum_div]
  exact sum_le_sum fun c _ => tail_le_sq hz hm

/-- **The tail from a third moment** (§7.5): above twice the mean (with `z > 0`),
`(y − z)^+ ≤ |y − ȳ|³/(z/2)²`. -/
theorem tail_le_cube {y m z : ℝ} (hz : 0 < z) (hm : 2 * m ≤ z) :
    max (y - z) 0 ≤ |y - m| ^ 3 / (z / 2) ^ 2 := by
  refine max_le ?_ (by positivity)
  rcases le_or_gt y z with hyz | hyz
  · have : y - z ≤ 0 := by linarith
    exact this.trans (by positivity)
  · have hq : 0 < z / 2 := by positivity
    have hd : z / 2 < y - m := by linarith
    have habs : |y - m| = y - m := abs_of_pos (by linarith)
    rw [habs, le_div_iff₀ (by positivity)]
    have hsq : (z / 2) ^ 2 ≤ (y - m) ^ 2 := by
      exact pow_le_pow_left₀ hq.le hd.le 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ y - m)]

/-- A window of bounded length: if every `|x_c| ≤ B` then `Σ |x_c|³ ≤ B Σ x_c²`. -/
theorem sum_abs_cube_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {B : ℝ} (hB : ∀ c ∈ s, |x c| ≤ B) :
    ∑ c ∈ s, |x c| ^ 3 ≤ B * ∑ c ∈ s, x c ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  have h := hB c hc
  have : |x c| ^ 3 = |x c| * x c ^ 2 := by rw [pow_succ', sq_abs]
  rw [this]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- **Clipping is 1-Lipschitz**: `|min(a, L) − min(b, L)| ≤ |a − b|`. -/
theorem clip_lipschitz (a b L : ℝ) : |min a L - min b L| ≤ |a - b| := by
  refine (abs_min_sub_min_le_max a L b L).trans ?_
  simp

/-- **Cauchy–Schwarz over the columns**: `Σ |x_c| ≤ √(N Σ x_c²)` with `N = |s|`. -/
theorem sum_abs_le_sqrt {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ c ∈ s, |x c| ≤ √(s.card * ∑ c ∈ s, x c ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun c => |x c|)
  simp only [sq_abs] at h
  exact Real.le_sqrt_of_sq_le h

end Routing

end ExplicitMajority
