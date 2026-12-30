import ExplicitMajority.Central.Excess

/-!
# Charging the actual excesses against cap-tree outputs
-/

namespace ExplicitMajority.Central

open Finset Pool Formula SlotTree

variable {α : Type} (c : α → ℕ) (h : Bool) (K : ℕ)

theorem nodeGate_price (a b : SlotTree (Formula α)) (q : ℕ) :
    (nodeGate c h K a b q).charge c =
      (capGate K (Formula.charge c) a b (q+1)).charge (Formula.charge c) := by
  cases h <;> simp only [nodeGate, charge_subst, Bool.false_eq_true, ↓reduceIte, charge_dual, id_eq]

theorem emits_price (t : SlotTree (Formula α)) :
    value (Formula.charge c) (emits c h K t) ≤
      value (Formula.charge (Formula.charge c)) (capTree K (Formula.charge c) t) := by
  induction t with
  | leaf a => exact le_rfl
  | node a b ha hb =>
    rw [emits, capTree_node, value_append, value_append, value_append, value_append]
    refine add_le_add ?_ (add_le_add ha hb)
    rw [value_listOn, value, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    simp only [nodeGate_price, Function.comp_apply]
    exact sum_le_sum_of_subset fun q hq => mem_range.mpr
      ((mem_Ico.mp hq).2.trans_le (mergeSize_le K a b))

theorem overflow_bound : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} (c : α → ℕ) (h : Bool)
    (K d : ℕ) (a : List (Formula α)), a.length ≤ 2^d →
    ((value (Formula.charge c) (overflow c h K a):ℕ):ℝ) ≤
      C * (K:ℝ)^γ * d * Real.log (2*(a.length:ℝ))^2 * (value (Formula.charge c) a:ℕ) := by
  obtain ⟨C,hC,hb⟩ := charge_capTree_le
  refine ⟨C,hC,?_⟩
  intro α c h K d a ha
  have hp := Real.rpow_nonneg (Nat.cast_nonneg K) γ
  rw [overflow]
  split
  · subst a
    simp [value]
  · rename_i hn
    have ht := height_ofList_le d a hn ha
    refine (Nat.cast_le.mpr (emits_price c h K (ofList a hn))).trans
      ((hb K (Formula.charge c) (ofList a hn)).trans ?_)
    rw [slots_ofList]
    unfold value
    gcongr

end ExplicitMajority.Central
