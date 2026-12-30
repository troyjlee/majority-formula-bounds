import MajorityLower.Layers
import MajorityLower.Transport
import MajorityLower.Pool
import MajorityLower.Square

/-!
# Variable-leaf lower bound for exact majority

The exponent 50857/20000 is exactly 2.54285. The two alternatives in the
hypothesis choose a single tie convention for the entire truth table.
-/

namespace MajorityLower
open ExplicitMajority

theorem and_subadditive (n : ℕ) : AndLaw n θ :=
  gate_of_payments n poolLaw squareLaw

/-- The uniform qth moment of sensitivity is a lower bound on the number
of leaves of *any* monotone formula. The exact price of a variable cancels
the loss in the comparison between the score and the moment. -/
theorem uniform_moment_lower_bound {n : ℕ} (F : Formula (Fin n)) :
    (∑ x : Cube n, deg (value F) x ^ ((50857:ℝ)/20000)) / (2:ℝ)^n ≤ (F.leaves : ℝ) := by
  let μ : Cube n → ℝ := fun _ => 1
  have good : Good μ := ⟨fun _ => one_pos, fun _ _ => by simpa [μ] using rho_one⟩
  have single (i : Fin n) : score θ μ (value (.var i)) ≤ (1-θ/2)*(2:ℝ)^n := by
    simp [score, moment, penalty, deg, edge, μ, piv_var, Cube]
    linarith
  have h := (score_ge θ_nn good (value F)).trans
    (score_le_price (and_subadditive n) good single F)
  simp only [moment, μ, one_mul] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 1-θ/2 by linarith [θ_le])
  rw [mul_left_comm (1-θ/2) (F.leaves : ℝ)]
  exact h

/-- Either central threshold, indexed by the Hamming weight just below it. -/
theorem central_threshold_lower_bound {n j : ℕ} (hj : j < n)
    (h₀ : j ≤ n/2) (h₁ : n-(j+1) ≤ n/2)
    (F : Formula (Fin n)) (he : ∀ x, F.eval x = decide (j+1 ≤ weight x)) :
    ((n:ℝ)/2) ^ ((50857:ℝ)/20000) / 61000 ≤ (F.leaves : ℝ) :=
  bound_of_andLaw θ_nn θ_le (and_subadditive n) hj h₀ h₁ F he

/-- Every binary monotone formula computing exact majority has at least
(n/2)^2.54285 / 61000 variable leaves. Constant leaves are free. -/
theorem majority_lower_bound {n : ℕ} (F : Formula (Fin n))
    (he : (∀ x, F.eval x = decide (n < 2*weight x)) ∨
          (∀ x, F.eval x = decide (n ≤ 2*weight x))) :
    ((n:ℝ)/2) ^ ((50857:ℝ)/20000) / 61000 ≤ (F.leaves : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by norm_num : (50857:ℝ)/20000 ≠ 0)]
  rcases he with h|h
  · apply central_threshold_lower_bound (j := n/2) (by omega) (by omega) (by omega)
    intro x
    rw [h, decide_eq_decide]
    omega
  · apply central_threshold_lower_bound (j := (n-1)/2) (by omega) (by omega) (by omega)
    intro x
    rw [h, decide_eq_decide]
    omega

end MajorityLower
