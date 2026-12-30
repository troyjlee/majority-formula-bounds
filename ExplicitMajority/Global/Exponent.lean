import ExplicitMajority.Ranks.Valiant
import ExplicitMajority.Threshold

/-!
# Constants in the explicit threshold bound

All schedule constants are exact rationals. The numerical bounds use the logarithm
series with a proved tail estimate and rational enclosures for the square root.
-/

namespace ExplicitMajority

noncomputable section

/-- Base exponent of the second pass. -/
def v : ℝ := (2 * γ + 2/3 - 0.02500121/3)⁻¹

/-- Baseline growth exponent. -/
def tau : ℝ := 0.02500466 * v

/-- Target pre-copy multiplier exponent. -/
def preCopy : ℝ := (2 - 2 * v) * γ

/-- Threshold size exponent of Section 5. -/
def alpha : ℝ := 3 + preCopy + 2 * tau

set_option maxHeartbeats 3000000 in
private theorem log_two :
    0.69314718055994530941 < Real.log 2 ∧ Real.log 2 < 0.69314718055994530942 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/2) (by norm_num) 72
  rw [show (1 : ℝ) - 1/2 = 2⁻¹ by norm_num, Real.log_inv, abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
private theorem log_phi_lower :
    0.21193535550034186191 < Real.log (Real.sqrt 5 - 1) := by
  have hs : 1.236067977499789696409 < Real.sqrt 5 - 1 := by
    rw [lt_sub_iff_add_lt, Real.lt_sqrt (by norm_num)]
    norm_num
  apply lt_trans _ (Real.log_lt_log (by norm_num) hs)
  have h := Real.abs_log_sub_add_sum_range_le (x := -0.236067977499789696409) (by norm_num) 36
  rw [show (1 : ℝ) - -0.236067977499789696409 = 1.236067977499789696409 by norm_num, abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

set_option maxHeartbeats 3000000 in
private theorem log_phi_upper :
    Real.log (Real.sqrt 5 - 1) < 0.21193535550034186193 := by
  have hs : Real.sqrt 5 - 1 < 1.236067977499789696410 := by
    rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp : 0 < Real.sqrt 5 - 1 := by
    rw [sub_pos, Real.lt_sqrt (by norm_num)]
    norm_num
  apply lt_trans (Real.log_lt_log hp hs)
  have h := Real.abs_log_sub_add_sum_range_le (x := -0.236067977499789696410) (by norm_num) 36
  rw [show (1 : ℝ) - -0.236067977499789696410 = 1.236067977499789696410 by norm_num, abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem gamma_bounds :
    5.270559453959663797 < γ ∧ γ < 5.270559453959663799 := by
  have hl := log_phi_lower
  have hu := log_phi_upper
  have hp : 0 < Real.log (Real.sqrt 5 - 1) := by linarith
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    linarith [log_two.1]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    linarith [log_two.2]

theorem v_bounds : 0.0892900844141478458 < v ∧ v < 0.0892900844141478460 := by
  have hg := gamma_bounds
  have hp : 0 < 2 * γ + 2/3 - 0.02500121/3 := by linarith
  rw [v, ← one_div, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem tau_pos : 0 < tau := by unfold tau; linarith [v_bounds.1]

theorem preCopy_pos : 0 < preCopy :=
  mul_pos (by linarith [v_bounds.2]) (by linarith [gamma_bounds.1])

theorem alpha_bounds : 12.604366847215935 < alpha ∧ alpha < 12.604366847215936 := by
  have hv := v_bounds
  have hg := gamma_bounds
  have hl := mul_le_mul
    (show (2 - 2 * 0.0892900844141478460 : ℝ) ≤ 2 - 2 * v by linarith)
    hg.1.le (by norm_num) (by linarith)
  have hu := mul_le_mul
    (show 2 - 2 * v ≤ 2 - 2 * 0.0892900844141478458 by linarith)
    hg.2.le (by linarith) (by norm_num)
  unfold alpha preCopy tau
  constructor <;> linarith

theorem leaves_le_decimal {build : Builder} (h : LeafExponent build alpha) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : Fin n, ((build n j).leaves : ℝ) ≤ (n : ℝ) ^ (12.604367 : ℝ) := by
  have hp : 0 < 12.604367 - alpha := by linarith [alpha_bounds.2]
  simpa only [add_sub_cancel] using h _ hp

end

end ExplicitMajority
