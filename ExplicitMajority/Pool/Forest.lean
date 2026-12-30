import ExplicitMajority.Pool.Types

/-!
# Height, width and slot accounting for the side forests

The group tree and each fine column have height at most 3l. Every
fine slot occurs in exactly one tree at the level.
-/

namespace ExplicitMajority.Pool

open Finset SlotTree Routing Side

variable {α β : Type} {l i p f : ℕ}

theorem graft_height (col : β → SlotTree α) (d : ℕ) (hc : ∀ k, (col k).height ≤ d)
    (G : SlotTree β) : (bindTree col G).height ≤ G.height+d := by
  induction G with
  | leaf k => simpa only [bindTree, SlotTree.height, zero_add] using hc k
  | node a b ha hb =>
    rw [bindTree, SlotTree.height, SlotTree.height]
    omega

theorem group_bound (hl : 4096 ≤ l) (i : ℕ) : groupSize l i ≤ 2^(3*l) := by
  have he := width_step hl (show i ≤ bottom l i+depth l by unfold bottom; omega)
  have hd := depth_bounds hl
  have hh := (h_bounds hl).2.2.2
  rw [mul_comm] at hh
  have := u_bounds l
  rw [groupSize]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem height_bound (hl : 4096 ≤ l) (i : ℕ) : (sideTree l i).height ≤ 6*l := by
  have hh : Ps l ≤ 2^(3*l) := by rw [mul_comm, pow_mul]; exact (sizes hl).2.2.2.2
  have hc (k : Fin (groupSize l i)) :
      (treeColumn (show 0 < Ps l from Nat.two_pow_pos _) k).height ≤ 3*l :=
    height_ofList_le _ _ _ (by simpa using hh)
  unfold sideTree capGroup
  refine (graft_height _ (3*l) hc _).trans ?_
  have ht := height_balancedTree_le (groupSize_pos l i) (group_bound hl i)
  omega

theorem slots_bound (hl : 4096 ≤ l) (i : ℕ) : (sideTree l i).slots.length ≤ 2^(6*l) := by
  have hh : Ps l ≤ 2^(3*l) := by rw [mul_comm, pow_mul]; exact (sizes hl).2.2.2.2
  rw [sideTree, group_slots]
  exact (Nat.mul_le_mul (group_bound hl i) hh).trans_eq
    (by rw [← pow_add, show 3*l+3*l = 6*l by omega])

theorem graft_sum (col : β → SlotTree α) (c : α → ℕ) (G : SlotTree β) :
    value c (bindTree col G).slots = value (fun k => value c (col k).slots) G.slots := by
  induction G with
  | leaf k => simp [bindTree, SlotTree.slots, value]
  | node a b ha hb =>
    simp only [value, bindTree, SlotTree.slots, List.map_append, List.sum_append] at *
    rw [ha, hb]

theorem group_sum_cost (hf : 0 < f) (hp : 0 < p) (c : Fin f × Fin p → ℕ) :
    value c (capGroup hf hp).slots = ∑ k, ∑ t, c (k,t) := by
  rw [capGroup, graft_sum, value, sum_slots_balancedTree]
  apply sum_congr rfl
  intro k _
  rw [value, treeColumn, slots_ofList, List.map_map, Fin.sum_univ_def]
  rfl

theorem level_sum {r : ℕ} (c : Fin (r*S l i) → Fin (Ps l) → ℕ) :
    (∑ k, value (fun v => c (partitionCols l r i (k,v.1)) v.2) (sideTree l i).slots) =
      ∑ j, ∑ t, c j t := by
  rw [← (partitionCols l r i).sum_comp (fun j => ∑ t, c j t), Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => group_sum_cost _ _ _

end ExplicitMajority.Pool
