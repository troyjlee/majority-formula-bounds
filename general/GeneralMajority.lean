import GeneralMajority.Middle

/-! # A logarithmic gain for general majority formulas

For every real 0 < c < 1/80, every De Morgan formula computing exact
majority has Ω_c(n² (log n)^c) literal occurrences. Both positive and
negative literals are allowed. The same constant works for either way
of breaking ties. Logarithms are natural.
-/

namespace GeneralMajority
open Majority Complexity

/-- Either convention for ties gives the required jump across the middle. -/
theorem majority_jump {n : ℕ} {f : BoolFn (Fin n)}
    (hf : f = majority n ∨ f = fun x => decide (n ≤ 2*ones x)) :
    JumpsAt f (n/2) := by
  rcases hf with rfl | rfl <;> intro x y hx hy <;>
    simp only [majority,ne_eq,decide_eq_decide] <;> omega

/-- General formula size, with constants free and each literal counted once
per occurrence. This version covers both strict and weak majority. -/
theorem formula_bound {c : ℝ} (hc : 0 < c) (hc' : c < 1/80) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, ∀ F : DeMorganFormula (Fin n),
      (F.eval = majority n ∨ F.eval = fun x => decide (n ≤ 2*ones x)) →
      b * (n:ℝ)^2 * (Real.log n)^c ≤ F.size := by
  obtain ⟨b,hb,h⟩ := Strong.jump_bound hc hc'
  exact ⟨b,hb,fun n F hf => h n F (majority_jump hf)⟩

/-- The minimum size in the notation of Note 151. -/
theorem majority_lower_bound {c : ℝ} (hc : 0 < c) (hc' : c < 1/80) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, b * (n:ℝ)^2 * (Real.log n)^c ≤ L (majority n) := by
  obtain ⟨b,hb,h⟩ := formula_bound hc hc'
  refine ⟨b,hb,fun n => ?_⟩
  obtain ⟨F,hF,size⟩ := exists_smallest_formula (majority n)
  rw [← size]
  exact h n F (.inl hF)

/-- A concrete exponent in the open range. -/
theorem one_hundredth :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, b * (n:ℝ)^2 * (Real.log n)^(1/100:ℝ) ≤ L (majority n) :=
  majority_lower_bound (by norm_num) (by norm_num)

end GeneralMajority
