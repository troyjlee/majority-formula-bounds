import MajorityLower
import ExplicitMajority.Ranks.Gates

/-! # Two-sided bounds on minimum monotone majority size

The search in ExplicitMajority supplies a minimum-leaf formula. Both bounds
count the same variable occurrences and hold for either convention on ties.
-/

namespace MajorityBounds

open ExplicitMajority

/-- A tie goes to true exactly when `weak` is true. -/
def Computes {n : ℕ} (weak : Bool) (F : Formula (Fin n)) : Prop :=
  ∀ x, F.eval x = if weak then decide (n ≤ 2 * weight x) else decide (n < 2 * weight x)

def cut (n : ℕ) (weak : Bool) : ℕ := if weak then (n+1)/2 else n/2+1

def optimum (n : ℕ) (weak : Bool) := thresholdGate n (cut n weak)

theorem computes_iff {n : ℕ} {weak : Bool} {F : Formula (Fin n)} :
    Computes weak F ↔ ∀ x, F.eval x = decide (cut n weak ≤ weight x) := by
  have e (x : Fin n → Bool) :
      (if weak then decide (n ≤ 2 * weight x) else decide (n < 2 * weight x)) =
        decide (cut n weak ≤ weight x) := by
    cases weak <;> simp [cut, decide_eq_decide] <;> omega
  simp only [Computes, e]

/-- One absolute constant works for both majority conventions and all n.
The search for the minimum formula has no polynomial running-time claim. -/
theorem monotone_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (weak : Bool),
    Computes weak (optimum n weak) ∧
    (∀ F : Formula (Fin n), Computes weak F → (optimum n weak).leaves ≤ F.leaves) ∧
    ((n:ℝ)/2) ^ ((50857:ℝ)/20000) / 61000 ≤ ((optimum n weak).leaves : ℝ) ∧
    ((optimum n weak).leaves : ℝ) ≤ C * (n : ℝ) ^ γ := by
  obtain ⟨C, hC, upper⟩ := leaves_thresholdGate_le
  refine ⟨C, hC, fun n weak => ?_⟩
  have h : Computes weak (optimum n weak) :=
    computes_iff.mpr (eval_thresholdGate n (cut n weak))
  refine ⟨h, fun _ he => leaves_thresholdGate_le_of_eval (computes_iff.mp he),
    MajorityLower.majority_lower_bound _ ?_, upper n (cut n weak)⟩
  cases weak
  · exact .inl h
  · exact .inr h

end MajorityBounds

/-- info: 'MajorityBounds.monotone_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MajorityBounds.monotone_bounds
