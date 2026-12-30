import ExplicitMajority.Pool.Capacity

/-!
# Counting nonempty emitted lists at a fixed height

Nodes of the same height have disjoint raw inputs. A node with a nonempty
reference prefix needs more than K reference marks. A node with a nonempty
emitted list needs more than K raw slots.
-/

namespace ExplicitMajority.Pool

open Side SlotTree Routing

variable {α : Type} {n l i k : ℕ}

def selected (P : SlotTree α → SlotTree α → Bool) (d : ℕ) : SlotTree α → ℕ
  | .leaf _ => 0
  | .node a b =>
    (if (node a b).height = d ∧ P a b then 1 else 0) + selected P d a + selected P d b

theorem selected_zero (P : SlotTree α → SlotTree α → Bool) (d : ℕ) (t : SlotTree α)
    (ht : t.height < d) : selected P d t = 0 := by
  induction t with
  | leaf => rfl
  | node a b ha hb =>
    rw [selected, ha, hb, ite_eq_right (by omega)] <;> unfold SlotTree.height at ht <;> omega

theorem selected_le (P : SlotTree α → SlotTree α → Bool) (d : ℕ) (m : α → Bool)
    (hP : ∀ a b, P a b → n ≤ (node a b).raw m) (t : SlotTree α) :
    selected P d t * n ≤ t.raw m := by
  induction t with
  | leaf => simp [selected]
  | node a b ha hb =>
    rw [selected]
    split
    · rename_i ht
      have he := ht.1
      rw [SlotTree.height] at he
      rw [selected_zero P d a (by omega), selected_zero P d b (by omega),
        add_zero, add_zero, one_mul]
      exact hP a b ht.2
    · rw [zero_add, add_mul, raw_node]
      exact Nat.add_le_add ha hb

def contributes (K : ℕ) (m : α → Bool) (a b : SlotTree α) :=
  decide (0 < ((capMerge K m a b).drop K).count true)

theorem contributing_le (hn : 0 < n) (d : ℕ) (m : α → Bool) (t : SlotTree α) :
    selected (contributes n m) d t * n ≤ t.raw m := by
  apply selected_le
  intro a b hp
  rw [contributes, decide_eq_true_eq, count_drop_capMerge hn] at hp
  rw [raw_node]
  omega

theorem raw_all (t : SlotTree α) : t.raw (fun _ => true) = t.slots.length := by
  induction t with
  | leaf a => simp [raw, SlotTree.slots]
  | node a b ha hb => rw [raw_node, ha, hb, SlotTree.slots, List.length_append]

def emits (K : ℕ) (m : α → Bool) (a b : SlotTree α) :=
  decide (0 < ((capMerge K m a b).drop K).length)

theorem emitting_le (n : ℕ) (d : ℕ) (m : α → Bool) (t : SlotTree α) :
    selected (emits n m) d t * n ≤ t.slots.length := by
  rw [← raw_all]
  apply selected_le
  intro a b hp
  rw [emits, decide_eq_true_eq, List.length_drop] at hp
  have h (s : SlotTree α) : (capPass n m s).length ≤ s.slots.length := by
    have := length_capPass_add_capEmits n m s
    omega
  have hl : (capMerge n m a b).length = (capPass n m a).length + (capPass n m b).length := by
    rw [capMerge, sortMarks_eq, length_markRun, count_true_add_count_false, List.length_append]
  rw [raw_all, SlotTree.slots, List.length_append]
  have := h a
  have := h b
  omega

def sideTree (l i : ℕ) :=
  capGroup (groupSize_pos l i) (show 0 < Ps l from Nat.two_pow_pos _)

theorem reference_lists (hl : 4096 ≤ l) (hk : bottom l i ≤ k) (hi : k ≤ i)
    (r d : ℕ) :
    r*S l (bottom l i) * selected (contributes (K l) (reference (cut l i k))) d
      (sideTree l i) ≤ r*S l k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < K l from Nat.two_pow_pos _)
  rw [mul_assoc, ← quota, ← prefixSize_eq hl hk hi]
  apply Nat.mul_le_mul_left
  unfold prefixSize
  rw [count_capPass_add_capEmits]
  exact contributing_le (Nat.two_pow_pos _) _ _ _

theorem group_slots {f p : ℕ} (hf : 0 < f) (hp : 0 < p) :
    (capGroup hf hp).slots.length = f*p := by
  rw [← raw_all, raw_group]
  simp [weight]

theorem outward_lists (hl : 4096 ≤ l) (r i d : ℕ)
    (m : Fin (groupSize l i) × Fin (Ps l) → Bool) :
    r*S l (bottom l i) * selected (emits (K l) m) d (sideTree l i) ≤ r*S l (i+block l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < K l from Nat.two_pow_pos _)
  rw [mul_assoc, ← quota, ← outward_size hl]
  apply (Nat.mul_le_mul_left _ (emitting_le (K l) d m (sideTree l i))).trans
  rw [sideTree, group_slots, ← mul_assoc, mul_assoc r, groupSize_mul]
  omega

theorem center_lists (hl : 4096 ≤ l) (r d : ℕ) (m : Fin (P₀ l) → Bool) :
    r * selected (emits (K l) m) d
      (balancedTree (P₀ l) (Nat.two_pow_pos _)) ≤ r*S l (first l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < K l from Nat.two_pow_pos _)
  rw [mul_assoc, ← quota]
  apply (Nat.mul_le_mul_left _ (emitting_le (K l) d m _)).trans
  erw [slots_balancedTree, List.length_finRange]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (center_size hl r)

end ExplicitMajority.Pool
