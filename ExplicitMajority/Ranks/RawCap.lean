import ExplicitMajority.Formula.Basic

/-!
# The raw cap identity

Manuscript, Lemma "Cap trees", equation (rawcap). A node of a cap tree keeps the first `K`
positions of each child's sorted list. If the raw subtrees of the two children hold `a₁` and
`a₂` marks, output `h ≤ 2K` of the merge tests `min(a₁, K) + min(a₂, K) ≥ h`. This equals the
conjunction of three edge ranks on the raw slots, `[a₁ + a₂ ≥ h] ∧ [a₁ ≥ h - K] ∧ [a₂ ≥ h - K]`,
with truncated subtraction (`cap_rank_iff`). `eval_rawCap` states the same for three formulas
that compute the three edge ranks.
-/

namespace ExplicitMajority

/-- **Raw cap identity.** For `h ≤ 2K`, `min(u, K) + min(v, K) ≥ h` holds exactly when
`u + v ≥ h`, `u ≥ h - K` and `v ≥ h - K` (truncated subtraction). -/
theorem cap_rank_iff (u v K h : ℕ) (hh : h ≤ 2 * K) :
    h ≤ min u K + min v K ↔ h ≤ u + v ∧ h - K ≤ u ∧ h - K ≤ v := by
  omega

/-- The AND of formulas for the three edge ranks computes the capped test `min(a₁, K) +
min(a₂, K) ≥ h`. -/
theorem eval_rawCap {α : Type*} (x : α → Bool) {a₁ a₂ K h : ℕ} (hh : h ≤ 2 * K)
    {G F₁ F₂ : Formula α} (hG : G.eval x = decide (h ≤ a₁ + a₂))
    (hF₁ : F₁.eval x = decide (h - K ≤ a₁)) (hF₂ : F₂.eval x = decide (h - K ≤ a₂)) :
    (Formula.and G (Formula.and F₁ F₂)).eval x = decide (h ≤ min a₁ K + min a₂ K) := by
  simp only [Formula.eval, hG, hF₁, hF₂]
  rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
  exact (cap_rank_iff a₁ a₂ K h hh).symm

end ExplicitMajority
