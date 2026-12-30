import ExplicitMajority.Routing.Ordered
import ExplicitMajority.Routing.Caps

/-!
# Transfers: marks past the cutoffs of a reference profile

Manuscript §6.2 ("Fixed inward and outward transfers"). At side level `i` a cap-`K` tree runs on
the raw inputs of each fine column and over its group. The emitted lists and the root are sliced at
the prefix lengths that a *reference profile* (exactly `z` marks in every fine column) produces in
them. "Removing the marks above `z` in each column and then extending each count to `z` shows, by
monotonicity and conservation, that the marks past this cutoff number at most the sum of
`(y − z)^+` over the fine columns."

* `excess_le_of_mono`: for any family of output counts that is monotone in the marks and conserves
  them, the outputs' excess over their values on a reference profile `m_ref` is at most the number
  of marks of the input outside `m_ref`.
* `capCount_excess_le`: the same for a cap tree with cap `K ≥ 1`, its root list and every emitted
  list (proved by induction on the tree).
* `count_drop_capMerge`, `count_capEmits_eq_zero`: a node emits `min(a₁, K) + min(a₂, K) − K`
  marks, and a subtree with at most `K` marks emits none: "no reference profile emits marks inside
  a fine column".
* `transfer_excess`: the fine columns are subtrees `col c` of the tree, grafted at the leaves of the
  group tree `G` (`bindTree col G`). For any reference profile with at most `K` marks in every fine
  column, fixed before the input, the marks of any input past the reference cutoffs (root and
  emitted lists) number at most `Σ_c (y_c − z_c)^+`. The cutoffs are the reference's counts, so the
  slice points are fixed wiring.
-/

namespace ExplicitMajority

namespace Routing

open Finset SlotTree

variable {α : Type*}

/-- **Marks past a reference profile's cutoffs, by monotonicity and conservation.** If the output
counts `f m k` are monotone in the marks `m` and sum to the number of marks, their excess over the
counts of a reference profile `m_ref` is at most the number of marks of `m` outside `m_ref`. -/
theorem excess_le_of_mono {κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (f : (α → Bool) → κ → ℕ)
    (hmono : ∀ m m' : α → Bool, (∀ a, m a = true → m' a = true) → ∀ k, f m k ≤ f m' k)
    (hcons : ∀ m, ∑ k, f m k = (univ.filter fun a => m a = true).card) (m mref : α → Bool) :
    ∑ k, (f m k - f mref k) ≤ (univ.filter fun a => m a = true ∧ mref a = false).card := by
  set m' : α → Bool := fun a => m a && mref a with hm'
  have h1 : ∀ k, f m' k ≤ f mref k := hmono m' mref fun a ha => by
    simp only [hm', Bool.and_eq_true] at ha; exact ha.2
  have h2 : ∀ k, f m' k ≤ f m k := hmono m' m fun a ha => by
    simp only [hm', Bool.and_eq_true] at ha; exact ha.1
  calc ∑ k, (f m k - f mref k) ≤ ∑ k, (f m k - f m' k) :=
        Finset.sum_le_sum fun k _ => Nat.sub_le_sub_left (h1 k) _
    _ = ∑ k, f m k - ∑ k, f m' k := Finset.sum_tsub_distrib _ fun k _ => h2 k
    _ = (univ.filter fun a => m a = true).card - (univ.filter fun a => m' a = true).card := by
        rw [hcons, hcons]
    _ = (univ.filter fun a => m a = true ∧ mref a = false).card := by
        have hsplit : (univ.filter fun a => m a = true) =
            (univ.filter fun a => m' a = true) ∪ (univ.filter fun a => m a = true ∧ mref a = false) := by
          ext a; simp only [hm', mem_union, mem_filter, mem_univ, true_and, Bool.and_eq_true]
          cases m a <;> cases mref a <;> simp
        have hdisj : Disjoint (univ.filter fun a => m' a = true)
            (univ.filter fun a => m a = true ∧ mref a = false) := by
          rw [disjoint_filter]; intro a _ ha hb
          simp only [hm', Bool.and_eq_true] at ha; rw [ha.2] at hb; exact Bool.noConfusion hb.2
        rw [hsplit, card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

/-- A node emits `min(a₁, K) + min(a₂, K) − K` marks, where `a_i` are the raw marks below its
children: a function of the children's raw counts, zero when the node's subtree has at most `K`
marks. -/
theorem count_drop_capMerge {K : ℕ} (hK : 1 ≤ K) (m : α → Bool) (l r : SlotTree α) :
    ((capMerge K m l r).drop K).count true = min (l.raw m) K + min (r.raw m) K - K := by
  rw [capMerge, capPass_eq hK, capPass_eq hK, sortMarks_markRun_append, drop_markRun,
    count_true_markRun]

theorem length_capEmits (K : ℕ) (m m' : α → Bool) (t : SlotTree α) :
    (capEmits K m t).length = (capEmits K m' t).length := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp only [capEmits, List.length_cons, List.length_append, ihl, ihr]

theorem count_capMerge_take {K : ℕ} (hK : 1 ≤ K) (m : α → Bool) (l r : SlotTree α) :
    ((capMerge K m l r).take K).count true = min (min (l.raw m) K + min (r.raw m) K) K := by
  rw [capMerge, capPass_eq hK, capPass_eq hK, sortMarks_markRun_append, take_markRun,
    count_true_markRun]

/-- **Marks past the cutoffs of a reference profile, for a cap tree.** For marks `m` and a
reference profile `m_ref`, the excess of `m` over `m_ref` in the root's list plus the excesses in
all emitted lists are at most the marks of `m` outside `m_ref`. -/
theorem capCount_excess_le {K : ℕ} (hK : 1 ≤ K) (m mref : α → Bool) (t : SlotTree α) :
    ((capPass K m t).count true - (capPass K mref t).count true) +
        (List.zipWith (fun e e' => e.count true - e'.count true) (capEmits K m t)
          (capEmits K mref t)).sum ≤
      (t.slots.filter fun a => m a && !mref a).length := by
  induction t with
  | leaf a =>
    cases hm : m a <;> cases hr : mref a <;> simp [capPass, capEmits, slots, hm, hr]
  | node l r ihl ihr =>
    have hl := count_capPass hK m l
    have hl' := count_capPass hK mref l
    have hr := count_capPass hK m r
    have hr' := count_capPass hK mref r
    simp only [capPass, capEmits]
    rw [← capMerge, ← capMerge, List.zipWith_cons_cons, List.sum_cons,
      List.zipWith_append (length_capEmits K m mref l), List.sum_append, count_capMerge_take hK,
      count_capMerge_take hK, count_drop_capMerge hK, count_drop_capMerge hK]
    simp only [slots, List.filter_append, List.length_append]
    omega

/-- A subtree with at most `K` marks emits none: every node below it has at most `K` marks. -/
theorem count_capEmits_eq_zero {K : ℕ} (hK : 1 ≤ K) (m : α → Bool) :
    ∀ t : SlotTree α, t.raw m ≤ K → ∀ e ∈ capEmits K m t, e.count true = 0
  | .leaf _, _ => by simp [capEmits]
  | .node l r, ht => by
    intro e he
    simp only [capEmits, List.mem_cons, List.mem_append] at he
    rw [raw_node] at ht
    rcases he with rfl | he | he
    · rw [count_drop_capMerge hK]; omega
    · exact count_capEmits_eq_zero hK m l (by omega) e he
    · exact count_capEmits_eq_zero hK m r (by omega) e he

theorem sum_zipWith_of_zero (L L' : List (List Bool)) (hlen : L.length = L'.length)
    (h0 : ∀ e ∈ L', e.count true = 0) :
    (List.zipWith (fun e e' => e.count true - e'.count true) L L').sum =
      (L.map (List.count true)).sum := by
  induction L generalizing L' with
  | nil => cases L' <;> simp_all
  | cons e L ih =>
    cases L' with
    | nil => simp at hlen
    | cons e' L' =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
      rw [h0 e' List.mem_cons_self, Nat.sub_zero,
        ih L' (by simpa using hlen) fun x hx => h0 x (List.mem_cons_of_mem _ hx)]

/-- **Marks past the cutoffs of a reference profile fixed in advance** (§6.2). The cap-`K` tree
runs on the raw slots of each fine column (`col c` is the subtree of fine column `c`) and over
their group `G`, i.e. on `bindTree col G`. Let `m_ref` be any reference profile with at most `K`
marks in every fine column, fixed before the input. For every input `m`, the marks of `m` past the
reference cutoffs, at the root and in every emitted list (a sorted list holds
`(count(m) − count(m_ref))^+` marks past its reference prefix), number at most
`Σ_c (y_c − z_c)^+`, where `y_c` and `z_c` count the marks of `m` and of `m_ref` in column `c`. -/
theorem transfer_excess {ι : Type*} {K : ℕ} (hK : 1 ≤ K) (col : ι → SlotTree α)
    (m mref : α → Bool) (G : SlotTree ι) (hz : ∀ c ∈ G.slots, (col c).raw mref ≤ K) :
    ((capPass K m (bindTree col G)).count true - (capPass K mref (bindTree col G)).count true) +
        (List.zipWith (fun e e' => e.count true - e'.count true) (capEmits K m (bindTree col G))
          (capEmits K mref (bindTree col G))).sum ≤
      (G.slots.map fun c => (col c).raw m - (col c).raw mref).sum := by
  induction G with
  | leaf c =>
    have hzc := hz c (by simp [slots])
    simp only [bindTree, slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [sum_zipWith_of_zero _ _ (length_capEmits K m mref (col c))
      (count_capEmits_eq_zero hK mref (col c) hzc)]
    have h1 := count_capPass_add_capEmits K m (col c)
    have a1 := count_capPass hK m (col c)
    have a2 := count_capPass hK mref (col c)
    omega
  | node l r ihl ihr =>
    have hl : ∀ c ∈ l.slots, (col c).raw mref ≤ K := fun c hc => hz c (by simp [slots, hc])
    have hr : ∀ c ∈ r.slots, (col c).raw mref ≤ K := fun c hc => hz c (by simp [slots, hc])
    have il := ihl hl
    have ir := ihr hr
    have a1 := count_capPass hK m (bindTree col l)
    have a2 := count_capPass hK mref (bindTree col l)
    have a3 := count_capPass hK m (bindTree col r)
    have a4 := count_capPass hK mref (bindTree col r)
    simp only [bindTree, capPass, capEmits]
    rw [← capMerge, ← capMerge, List.zipWith_cons_cons, List.sum_cons,
      List.zipWith_append (length_capEmits K m mref _), List.sum_append, count_capMerge_take hK,
      count_capMerge_take hK, count_drop_capMerge hK, count_drop_capMerge hK]
    simp only [slots, List.map_append, List.sum_append]
    omega

end Routing

end ExplicitMajority
