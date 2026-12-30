import ExplicitMajority.Schedule.Digits

/-!
# Weighted return bounds with all digit constants supplied
-/

namespace ExplicitMajority.Schedule

open BinaryLog

/-- Upper bound on the base-64 logarithm of the total cost per input.
The cost is that of the 64 formulas themselves. -/
theorem kappa_bound :
    Real.log (((digit64.outs.map Formula.leaves).sum : ℝ) / 64) <
      (kappa64 : ℝ) * Real.log 64 := by
  have h : hi 966032 - lo 64 < kappa64 * lo 64 := by decide +kernel
  have hk : (0 : ℝ) ≤ kappa64 := by norm_num [kappa64]
  have hc := Rat.cast_lt (K := ℝ) |>.mpr h
  push_cast at hc
  have hz := mul_lt_mul_of_pos_right hc (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  have hl := (integer 64 (by decide)).1
  have hu := (integer 966032 (by decide)).2
  rw [show (digit64.outs.map Formula.leaves).sum = 966032 from sum_leaves_digit64,
    Real.log_div (by positivity) (by norm_num)]
  norm_num only [Nat.cast_ofNat] at hl hu ⊢
  linarith [mul_le_mul_of_nonneg_left hl hk]

def ReturnPrice {q : ℕ} [NeZero q] (D : DigitOp (Fin q)) (dm : ℕ) (b w : ℚ) (C : ℝ) : Prop :=
  ∀ (A : ℚ), 1 ≤ A → ∀ (S : ℕ) (c : Pos q S → ℕ),
    let P := ((q ^ S : ℕ) : ℝ)
    (totalCost D A S c (bestRots D A S c) : ℝ) ≤
      2 * ((S : ℝ) + 1) ^ (q + 1) *
        max 1 (max (C * Real.log (2 * P) ^ 2 * P ^ γ * (A : ℝ) ^ (-(b : ℝ)))
          (((q : ℝ) * dm * P / A) ^ (w : ℝ))) * ∑ u, (c u : ℝ)

/-- One constant for all three digits, all depths, all rational cutoffs A ≥ 1
and all incoming costs. The selected common rotations are the actual bestRots. -/
theorem return_prices : ∃ C : ℝ, 0 < C ∧ ReturnPrice digit2 3 beta2 omega2 C ∧
    ReturnPrice digit4 7 beta4 omega4 C ∧ ReturnPrice digit64Fin 127 beta64 omega64 C := by
  obtain ⟨C, hc, ht⟩ := totalCost_bestRots_le
  have key {q : ℕ} [NeZero q] (D : DigitOp (Fin q)) (dm : ℕ) (b w : ℚ)
      (hd : ∀ i, D.d i ≤ dm) (hb : 0 ≤ (b : ℝ)) (hw : 0 ≤ (w : ℝ))
      (h : Pressure.Certified D b w) : ReturnPrice D dm b w C := by
    intro A hA S cost
    exact (ht D A S cost).trans (mul_le_mul_of_nonneg_right
      (retBound_le_price D A hA S hc.le dm hd hb hw h.beta h.omega) (by positivity))
  refine ⟨C, hc,
    key _ _ _ _ (by decide +kernel) (by norm_num [beta2]) (by norm_num [omega2]) Pressure.two,
    key _ _ _ _ (by decide +kernel) (by norm_num [beta4]) (by norm_num [omega4]) Pressure.four,
    key _ _ _ _ ?_ (by norm_num [beta64]) (by norm_num [omega64]) Pressure.sixtyFour⟩
  simp only [d_digit64Fin]
  decide +kernel

end ExplicitMajority.Schedule
