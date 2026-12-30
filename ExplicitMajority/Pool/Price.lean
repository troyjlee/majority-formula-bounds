import ExplicitMajority.Pool.Gate

/-!
# Total price of the pooled signed comparison

Sum the charge of each actual formula over the 2K outputs and every
baseline. Zero-price padding has no effect. No input invariant is needed.
-/

namespace ExplicitMajority.Pool

open Finset Formula

variable {α : Type} {l r t : ℕ}

theorem pair_cost (G : Graphs) (W V : Columns l r t α) (c : α → ℕ) :
    (∑ j, ∑ i, (pair G W V j i).charge c) ≤
      W.cost (Formula.charge c) + V.cost (Formula.charge c) := by
  simp only [Fintype.sum_sum_type, pair, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
  exact Nat.add_le_add (W.raw_charge G false c) (V.raw_charge G true c)

theorem gate_charge : ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} {l r t : ℕ} (G : Graphs) (W V : Columns l r t α) (c : α → ℕ) (K : ℕ),
    (∑ j, ∑ i, (((gate G W V c K j i).charge c:ℕ):ℝ)) ≤
      C * (K:ℝ)^γ * Real.log (2*(maxHeight l t:ℝ))^2 *
        ((W.cost (Formula.charge c) + V.cost (Formula.charge c) : ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := charge_cappedComparison_le
  refine ⟨2*C, by positivity, ?_⟩
  intro α l r t G W V c K
  let Q := maxHeight l t
  let p := fun j i => (pair G W V j i).charge c
  let M := 2*C * (K:ℝ)^γ * Real.log (2*(Q:ℝ))^2
  have hm : 0 ≤ M := by
    unfold M
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)
  have hc (j : Fin r) : (∑ i, (((gate G W V c K j i).charge c:ℕ):ℝ)) ≤ M * (∑ i, p j i : ℕ) := by
    by_cases hK : K = 0
    · subst K
      simpa using mul_nonneg hm (Nat.cast_nonneg (α := ℝ) (∑ i, p j i))
    have hi (i : Fin (2*K)) : (((gate G W V c K j i).charge c:ℕ):ℝ) ≤
        C * (∑ i, p j i : ℕ) * (K:ℝ)^(γ-1) * Real.log (2*(Q:ℝ))^2 := by
      rw [gate, charge_subst]
      exact h Q K (p j) _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    refine (sum_le_sum fun i _ => hi i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hk : (K:ℝ) ≠ 0 := by exact_mod_cast hK
    rw [Real.rpow_sub_one hk]
    unfold M
    field_simp
  refine (sum_le_sum fun j _ => hc j).trans ?_
  rw [← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pair_cost G W V c)) hm

end ExplicitMajority.Pool
