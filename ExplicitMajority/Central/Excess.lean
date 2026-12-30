import ExplicitMajority.Central.Delivery

/-!
# Permanent excesses as formulas

Each internal node emits the ranks after K through its actual merge length. We use the raw block
implementation and take its dual on the high sign. The mark count
telescopes even when a node has fewer than 2K inputs.
-/

namespace ExplicitMajority.Central

open Finset Formula Pool SlotTree

variable {α : Type} (c : α → ℕ) (h : Bool) (K : ℕ)

def nodeGate (a b : SlotTree (Formula α)) (q : ℕ) :=
  let f := capGate K (Formula.charge c) a b (q+1)
  (if h then f.dual else f).subst id

theorem nodeGate_mark (a b : SlotTree (Formula α)) {q : ℕ} (hq : q < 2*K) (x : α → Bool) :
    flag h x (nodeGate c h K a b q) = decide (q <
      min (a.raw (flag h x)) K + min (b.raw (flag h x)) K) := by
  cases h <;> simp only [nodeGate, flag, ↓reduceIte, Bool.false_eq_true,
    eval_subst, id_eq, eval_dual, Bool.not_not, eval_capGate_raw (show q+1 ≤ 2*K by omega),
    Nat.succ_le_iff] <;> rfl

def mergeSize (a b : SlotTree (Formula α)) := min a.slots.length K + min b.slots.length K

theorem mergeSize_le (a b : SlotTree (Formula α)) : mergeSize K a b ≤ 2*K := by
  unfold mergeSize
  omega

def emits : SlotTree (Formula α) → List (Formula α)
  | .leaf _ => []
  | .node a b =>
    listOn (Ico K (mergeSize K a b)) (nodeGate c h K a b) ++ (emits a ++ emits b)

theorem emits_count (hK : 1 ≤ K) (t : SlotTree (Formula α)) (x : α → Bool) :
    count x h (emits c h K t) = t.raw (flag h x) - K := by
  induction t with
  | leaf f =>
    have hs := raw_le_length (flag h x) (SlotTree.leaf f)
    simp [slots] at hs
    rw [Nat.sub_eq_zero_of_le (hs.trans hK)]
    rfl
  | node a b ha hb =>
    let z := min (a.raw (flag h x)) K + min (b.raw (flag h x)) K
    have hz : z ≤ mergeSize K a b := Nat.add_le_add
      (min_le_min (a.raw_le_length _) le_rfl) (min_le_min (b.raw_le_length _) le_rfl)
    have he : ((Ico K (mergeSize K a b)).filter fun q => flag h x (nodeGate c h K a b q)) = Ico K z := by
      ext q
      simp only [mem_filter, mem_Ico]
      by_cases hq : q < mergeSize K a b
      · rw [nodeGate_mark _ _ _ _ _ (hq.trans_le (mergeSize_le K a b)), decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hq⟩,h.2⟩⟩
      · omega
    rw [emits, count_append, count_append, ha, hb, count_listOn, he, Nat.card_Ico, raw_node]
    unfold z
    omega

theorem emits_length (hK : 1 ≤ K) (t : SlotTree (Formula α)) :
    (emits c h K t).length = t.slots.length - K := by
  induction t with
  | leaf f => simp [emits, slots, Nat.sub_eq_zero_of_le hK]
  | node a b ha hb =>
    simp only [emits, List.length_append, ha, hb, listOn, List.length_map, length_sort,
      Nat.card_Ico, slots, mergeSize]
    omega

def overflow (a : List (Formula α)) :=
  if ha : a = [] then [] else emits c h K (SlotTree.ofList a ha)

theorem overflow_length (hK : 1 ≤ K) (a : List (Formula α)) :
    (overflow c h K a).length = a.length - K := by
  rw [overflow]
  split
  · subst a; simp
  · rw [emits_length _ _ _ hK, slots_ofList]

theorem overflow_count (hK : 1 ≤ K) (a : List (Formula α)) (x : α → Bool) :
    count x h (overflow c h K a) = count x h a - K := by
  rw [overflow]
  split
  · subst a
    simp [count, value]
  · rw [emits_count _ _ _ hK, SlotTree.raw, slots_ofList, count_map_eq_sum]
    rfl

end ExplicitMajority.Central
