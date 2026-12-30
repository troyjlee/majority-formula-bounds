import ExplicitMajority.Ranks.Gates
import ExplicitMajority.Ranks.RawCap

/-!
# Cap trees

Manuscript, Lemma 5 (Cap trees). A column of raw slots is organized as a binary tree whose leaves
are the slots. Each node passes up the first `K` positions of the sorted list of its subtree and
emits the rest of what its children passed up as one sorted list. The marks of a list come first
when it is sorted.

* `SlotTree α` is a binary tree whose leaves are slots of type `α`; `slots`, `height`, `raw m`
  (the number of marks among the raw slots) and `nodes` (the internal nodes, as pairs of
  children) describe it.
* The data flow: `capPass K m t` is the list that `t` passes to its parent, `capMerge K m l r` is the
  sorted merge at the node with children `l` and `r`, and `capEmits K m t` lists what every node
  of `t` emits. `capPass_eq_take`: a node passes up the first `K` positions of the sorted list of
  its raw subtree. `count_capPass_add_capEmits`: the root's list and the emitted lists together
  hold every mark of the column.
* The formulas: `capGate K c l r h` is equation (rawcap),
  `[a₁ + a₂ ≥ h] ∧ [a₁ ≥ h - K] ∧ [a₂ ≥ h - K]`, with each edge rank computed by `edgeRankFor`
  directly on the raw slots of the node or of one child, relabeled within that block to suit the
  costs `c`. `eval_capGate`: for `1 ≤ h ≤ 2K` it computes output `h` of the merge. On the high
  side the marks are the zeros, and the dual formula computes the output bit
  (`eval_capGate_dual`).
* The cost: `capTree K c t` lists the outputs `h = 1, …, 2K` of every node, both those passed up
  (`h ≤ K`) and those emitted (`h > K`). `charge_capTree_le`: their total cost is at most
  `C K^γ · height · log²(2Q) · S`, where `Q` is the number of slots and `S` their total cost.
  `balancedTree Q` has height at most `d` when `Q ≤ 2^d` (`height_balancedTree_le`), which gives
  the multiplier `K^γ T^{O(1)}` of the lemma (`charge_capTree_balanced_le`).
* The capped comparison of a low and a high column: `cappedComparison Q K c` lists the outputs
  `[h ≤ min(u, K) - min(w, K)]`, `1 - K ≤ h ≤ K`, each computed directly on the two raw columns by
  `signedRankFor`. Each costs at most `C S K^(γ-1) log²(2Q)`, for every cap `K`
  (`charge_cappedComparison_le`), and together they have as many true outputs as the top `K`
  positions of the two sorted columns have ones (`count_cappedComparison`).

As in the manuscript, the formulas read the raw slots directly; no formula for an intermediate
rank is substituted into another.
-/

namespace ExplicitMajority

open Formula

/-! ### Sorted lists of marks -/

/-- Sort a list of bits with the marks (`true`) first. -/
def sortMarks (l : List Bool) : List Bool := l.filter (fun b => b) ++ l.filter (fun b => !b)

/-- The sorted list with `a` marks followed by `b` unmarked positions. -/
def markRun (a b : ℕ) : List Bool := List.replicate a true ++ List.replicate b false

theorem count_true_markRun (a b : ℕ) : (markRun a b).count true = a := by
  simp [markRun, List.count_replicate]

theorem count_false_markRun (a b : ℕ) : (markRun a b).count false = b := by
  simp [markRun, List.count_replicate]

theorem length_markRun (a b : ℕ) : (markRun a b).length = a + b := by
  simp [markRun]

theorem filter_id_eq (l : List Bool) :
    l.filter (fun b => b) = List.replicate (l.count true) true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih, List.replicate_succ]

theorem filter_not_eq (l : List Bool) :
    l.filter (fun b => !b) = List.replicate (l.count false) false := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih, List.replicate_succ]

theorem sortMarks_eq (l : List Bool) : sortMarks l = markRun (l.count true) (l.count false) := by
  rw [sortMarks, filter_id_eq, filter_not_eq, markRun]

theorem sortMarks_markRun_append (a b a' b' : ℕ) :
    sortMarks (markRun a b ++ markRun a' b') = markRun (a + a') (b + b') := by
  rw [sortMarks_eq, List.count_append, List.count_append, count_true_markRun, count_true_markRun,
    count_false_markRun, count_false_markRun]

theorem take_markRun (a b K : ℕ) : (markRun a b).take K = markRun (min a K) (min b (K - a)) := by
  simp only [markRun, List.take_append, List.take_replicate, List.length_replicate]
  rw [Nat.min_comm K a, Nat.min_comm (K - a) b]

/-- Position `i` (from `0`) of a sorted list holds a mark exactly when `i` is below the number of
marks. -/
theorem getD_markRun (a b i : ℕ) : (markRun a b).getD i false = decide (i < a) := by
  simp only [markRun, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate]
  by_cases h : i < a
  · simp [h]
  · simp only [h, ite_false]
    split <;> simp

/-! ### Trees of slots -/

/-- A binary tree whose leaves are the slots of a column, of type `α`. -/
inductive SlotTree (α : Type*) where
  /-- A single raw slot. -/
  | leaf (a : α) : SlotTree α
  /-- A node with two children. -/
  | node (l r : SlotTree α) : SlotTree α
  deriving Repr

namespace SlotTree

variable {α : Type*}

/-- The raw slots below the subtree, from left to right. -/
def slots : SlotTree α → List α
  | leaf a => [a]
  | node l r => l.slots ++ r.slots

/-- The number of heights of internal nodes: `0` for a single slot. -/
def height : SlotTree α → ℕ
  | leaf _ => 0
  | node l r => max l.height r.height + 1

/-- The number of marks among the raw slots of the subtree, for the marks `m`. -/
def raw (m : α → Bool) (t : SlotTree α) : ℕ := (t.slots.map m).count true

/-- The internal nodes, each given by its two children, the root first. -/
def nodes : SlotTree α → List (SlotTree α × SlotTree α)
  | leaf _ => []
  | node l r => (l, r) :: (l.nodes ++ r.nodes)

theorem raw_node (m : α → Bool) (l r : SlotTree α) :
    (node l r).raw m = l.raw m + r.raw m := by
  simp [raw, slots, List.count_append]

theorem raw_le_length (m : α → Bool) (t : SlotTree α) : t.raw m ≤ t.slots.length := by
  simpa [raw] using List.count_le_length (a := true) (l := t.slots.map m)

theorem length_slots_pos (t : SlotTree α) : 0 < t.slots.length := by
  induction t with
  | leaf a => simp [slots]
  | node l r ihl ihr => simp only [slots, List.length_append]; omega

/-- The balanced tree on a nonempty list of slots: halve the list until single slots remain. -/
def ofList (l : List α) (hl : l ≠ []) : SlotTree α :=
  if h1 : l.length = 1 then leaf (l.head hl)
  else
    node (ofList (l.take (l.length / 2)) (by
        have := List.length_pos_iff.mpr hl
        simp only [Ne, List.take_eq_nil_iff, not_or]
        exact ⟨by omega, hl⟩))
      (ofList (l.drop (l.length / 2)) (by
        have := List.length_pos_iff.mpr hl
        rw [Ne, List.drop_eq_nil_iff]
        omega))
termination_by l.length
decreasing_by
  all_goals
    have := List.length_pos_iff.mpr hl
    simp only [List.length_take, List.length_drop]
    omega

theorem slots_ofList (l : List α) (hl : l ≠ []) : (ofList l hl).slots = l := by
  fun_induction ofList l hl with
  | case1 l hl h1 =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    rfl
  | case2 l hl h1 ihl ihr =>
    rw [slots, ihl, ihr, List.take_append_drop]

theorem height_ofList_le :
    ∀ (d : ℕ) (l : List α) (hl : l ≠ []), l.length ≤ 2 ^ d → (ofList l hl).height ≤ d
  | 0, l, hl, h => by
    have h0 := List.length_pos_iff.mpr hl
    have h1 : l.length = 1 := by simp at h; omega
    rw [ofList, dite_eq_left h1]
    simp [height]
  | d + 1, l, hl, h => by
    have h0 := List.length_pos_iff.mpr hl
    rw [ofList]
    split_ifs with h1
    · simp [height]
    · rw [pow_succ] at h
      have h2 := height_ofList_le d (l.take (l.length / 2)) (by
        simp only [Ne, List.take_eq_nil_iff, not_or]; exact ⟨by omega, hl⟩)
        (by simp only [List.length_take]; omega)
      have h3 := height_ofList_le d (l.drop (l.length / 2)) (by
        rw [Ne, List.drop_eq_nil_iff]; omega) (by simp only [List.length_drop]; omega)
      simp only [height]
      omega

end SlotTree

open SlotTree

variable {α : Type*}

/-! ### The data flow of a cap tree -/

/-- The list that the subtree `t` passes to its parent, for cap `K` and marks `m`. A slot passes
itself; a node passes the first `K` positions of the sorted merge of its children's lists. -/
def capPass (K : ℕ) (m : α → Bool) : SlotTree α → List Bool
  | .leaf a => [m a]
  | .node l r => (sortMarks (capPass K m l ++ capPass K m r)).take K

/-- The sorted merge at the node with children `l` and `r`: its first `K` positions are passed up,
the rest is emitted as one sorted list. Output `h` of the node is its position `h`. -/
def capMerge (K : ℕ) (m : α → Bool) (l r : SlotTree α) : List Bool :=
  sortMarks (capPass K m l ++ capPass K m r)

/-- The lists emitted by the nodes of `t`, the root first. -/
def capEmits (K : ℕ) (m : α → Bool) : SlotTree α → List (List Bool)
  | .leaf _ => []
  | .node l r => (capMerge K m l r).drop K :: (capEmits K m l ++ capEmits K m r)

theorem count_map_eq_raw (m : α → Bool) (t : SlotTree α) :
    (t.slots.map m).count true = t.raw m := rfl

theorem count_true_add_count_false (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    cases b <;> simp <;> omega

theorem count_false_map (m : α → Bool) (t : SlotTree α) :
    (t.slots.map m).count false = t.slots.length - t.raw m := by
  have h := count_true_add_count_false (t.slots.map m)
  rw [List.length_map] at h
  rw [raw]
  omega

/-- The list a subtree passes up is sorted, with `min(raw, K)` marks and `min(|slots|, K)`
positions. -/
theorem capPass_eq {K : ℕ} (hK : 1 ≤ K) (m : α → Bool) (t : SlotTree α) :
    capPass K m t = markRun (min (t.raw m) K) (min t.slots.length K - min (t.raw m) K) := by
  induction t with
  | leaf a =>
    have h1 : min 1 K = 1 := by omega
    cases ha : m a <;> simp [capPass, raw, slots, markRun, ha, h1]
  | node l r ihl ihr =>
    have hl := raw_le_length m l
    have hr := raw_le_length m r
    rw [capPass, ihl, ihr, sortMarks_markRun_append, take_markRun, raw_node]
    simp only [slots, List.length_append]
    congr 1 <;> omega

/-- **Lemma 5, what a node keeps.** A subtree passes up the first `K` positions of the sorted list
of its raw slots. -/
theorem capPass_eq_take {K : ℕ} (hK : 1 ≤ K) (m : α → Bool) (t : SlotTree α) :
    capPass K m t = (sortMarks (t.slots.map m)).take K := by
  have h := raw_le_length m t
  rw [capPass_eq hK, sortMarks_eq, count_map_eq_raw, count_false_map, take_markRun]
  congr 1
  omega

/-- The root of a subtree passes up `min(raw, K)` marks. -/
theorem count_capPass {K : ℕ} (hK : 1 ≤ K) (m : α → Bool) (t : SlotTree α) :
    (capPass K m t).count true = min (t.raw m) K := by
  rw [capPass_eq hK, count_true_markRun]

/-- Output `h` of the merge at a node is a mark exactly when
`min(a₁, K) + min(a₂, K) ≥ h`, where `a₁` and `a₂` count the marks below the two children. -/
theorem getD_capMerge {K h : ℕ} (hK : 1 ≤ K) (h1 : 1 ≤ h) (m : α → Bool) (l r : SlotTree α) :
    (capMerge K m l r).getD (h - 1) false = decide (h ≤ min (l.raw m) K + min (r.raw m) K) := by
  rw [capMerge, capPass_eq hK, capPass_eq hK, sortMarks_markRun_append, getD_markRun,
    decide_eq_decide]
  omega

/-- **Lemma 5, conservation.** The list passed up by the root and the lists emitted by all nodes
together hold every mark of the raw slots, for every cap `K`. -/
theorem count_capPass_add_capEmits (K : ℕ) (m : α → Bool) (t : SlotTree α) :
    (capPass K m t).count true + ((capEmits K m t).map (List.count true)).sum = t.raw m := by
  induction t with
  | leaf a => simp [capPass, capEmits, raw, slots]
  | node l r ihl ihr =>
    have hsplit : ((capMerge K m l r).take K).count true + ((capMerge K m l r).drop K).count true =
        (capPass K m l).count true + (capPass K m r).count true := by
      rw [← List.count_append, List.take_append_drop, capMerge, sortMarks_eq, count_true_markRun,
        List.count_append]
    simp only [capPass, capEmits, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      raw_node]
    rw [← capMerge]
    omega

/-- The positions are conserved too: the root's list and the emitted lists together have one
position per raw slot. -/
theorem length_capPass_add_capEmits (K : ℕ) (m : α → Bool) (t : SlotTree α) :
    (capPass K m t).length + ((capEmits K m t).map List.length).sum = t.slots.length := by
  induction t with
  | leaf a => simp [capPass, capEmits, slots]
  | node l r ihl ihr =>
    have hsplit : ((capMerge K m l r).take K).length + ((capMerge K m l r).drop K).length =
        (capPass K m l).length + (capPass K m r).length := by
      rw [← List.length_append, List.take_append_drop, capMerge, sortMarks_eq, length_markRun,
        count_true_add_count_false, List.length_append]
    simp only [capPass, capEmits, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      slots, List.length_append]
    rw [← capMerge]
    omega

/-! ### The formulas of a cap tree -/

theorem sum_getElem (l : List α) (c : α → ℕ) :
    ∑ i : Fin l.length, c l[i] = (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ∑ i : Fin (l.length + 1), c (a :: l)[i] = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin] at ih ⊢
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih,
      List.map_cons, List.sum_cons]

theorem count_map_eq_sum {β : Type*} (l : List β) (m : β → Bool) :
    (l.map m).count true = (l.map fun a => if m a = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : m a = true <;> simp [h, Nat.add_comm]

theorem weight_getElem (l : List α) (m : α → Bool) :
    weight (fun i : Fin l.length => m l[i]) = (l.map m).count true := by
  rw [weight, Finset.card_filter, count_map_eq_sum]
  exact sum_getElem l fun a => if m a = true then 1 else 0

/-- The edge rank `[θ ≤ raw]` on the raw slots of `t`: `edgeRankFor` on the block, relabeled
within the block to suit the costs `c` of its slots. -/
def blockRank (c : α → ℕ) (t : SlotTree α) (θ : ℕ) : Formula α :=
  (edgeRankFor t.slots.length θ fun i => c t.slots[i]).rename fun i => t.slots[i]

theorem eval_blockRank (c : α → ℕ) (t : SlotTree α) (θ : ℕ) (m : α → Bool) :
    (blockRank c t θ).eval m = decide (θ ≤ t.raw m) := by
  rw [blockRank, eval_rename, eval_edgeRankFor, weight_getElem, count_map_eq_raw]

/-- **Equation (rawcap).** Output `h` of the node with children `l` and `r`, computed directly on
the raw slots: `[a₁ + a₂ ≥ h] ∧ [a₁ ≥ h - K] ∧ [a₂ ≥ h - K]`, each edge rank on its own block. -/
def capGate (K : ℕ) (c : α → ℕ) (l r : SlotTree α) (h : ℕ) : Formula α :=
  .and (blockRank c (.node l r) h) (.and (blockRank c l (h - K)) (blockRank c r (h - K)))

/-- The gate tests `min(a₁, K) + min(a₂, K) ≥ h`, for `h ≤ 2K`. -/
theorem eval_capGate_raw {K h : ℕ} (hh : h ≤ 2 * K) (c : α → ℕ) (l r : SlotTree α)
    (m : α → Bool) :
    (capGate K c l r h).eval m = decide (h ≤ min (l.raw m) K + min (r.raw m) K) :=
  eval_rawCap m hh (by rw [eval_blockRank, raw_node]) (eval_blockRank c l _ m)
    (eval_blockRank c r _ m)

/-- **Lemma 5, the outputs of a node.** For `1 ≤ h ≤ 2K`, the gate computed on the raw slots gives
output `h` of the merge at the node with children `l` and `r` (the marks being the ones). -/
theorem eval_capGate {K h : ℕ} (hK : 1 ≤ K) (h1 : 1 ≤ h) (h2 : h ≤ 2 * K) (c : α → ℕ)
    (l r : SlotTree α) (m : α → Bool) :
    (capGate K c l r h).eval m = (capMerge K m l r).getD (h - 1) false := by
  rw [eval_capGate_raw h2, getD_capMerge hK h1]

/-- **Lemma 5, the high end, by duality.** On the high side the marks are the zeros. The dual gate
gives the bit at output `h`, which is one exactly when position `h` of the merge holds no mark. -/
theorem eval_capGate_dual {K h : ℕ} (hK : 1 ≤ K) (h1 : 1 ≤ h) (h2 : h ≤ 2 * K) (c : α → ℕ)
    (l r : SlotTree α) (x : α → Bool) :
    (capGate K c l r h).dual.eval x = !(capMerge K (fun a => !x a) l r).getD (h - 1) false := by
  rw [eval_dual, eval_capGate hK h1 h2]

/-- All outputs of the cap tree: for every node, its outputs `h = 1, …, 2K`, the first `K` passed
up and the rest emitted. -/
def capTree (K : ℕ) (c : α → ℕ) (t : SlotTree α) : List (Formula α) :=
  t.nodes.flatMap fun p => (List.range (2 * K)).map fun i => capGate K c p.1 p.2 (i + 1)

/-- The outputs of the high-side cap tree: the duals, with the same costs. -/
def capTreeHigh (K : ℕ) (c : α → ℕ) (t : SlotTree α) : List (Formula α) :=
  (capTree K c t).map Formula.dual

/-- Every formula of the cap tree is the gate of one of its nodes for some output
`1 ≤ h ≤ 2K`, so `eval_capGate` gives its meaning. -/
theorem mem_capTree {K : ℕ} {c : α → ℕ} {t : SlotTree α} {f : Formula α}
    (hf : f ∈ capTree K c t) :
    ∃ p ∈ t.nodes, ∃ h, 1 ≤ h ∧ h ≤ 2 * K ∧ f = capGate K c p.1 p.2 h := by
  simp only [capTree, List.mem_flatMap, List.mem_map, List.mem_range] at hf
  obtain ⟨p, hp, i, hi, rfl⟩ := hf
  exact ⟨p, hp, i + 1, by omega, by omega, rfl⟩

theorem capTree_leaf (K : ℕ) (c : α → ℕ) (a : α) : capTree K c (.leaf a) = [] := rfl

theorem capTree_node (K : ℕ) (c : α → ℕ) (l r : SlotTree α) :
    capTree K c (.node l r) = (List.range (2 * K)).map (fun i => capGate K c l r (i + 1)) ++
      (capTree K c l ++ capTree K c r) := by
  simp only [capTree, nodes, List.flatMap_cons, List.flatMap_append]

theorem charge_capTreeHigh (K : ℕ) (c : α → ℕ) (t : SlotTree α) :
    ((capTreeHigh K c t).map fun f => f.charge c).sum = ((capTree K c t).map fun f => f.charge c).sum := by
  simp only [capTreeHigh, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => charge_dual c f

/-! ### The cost of a cap tree -/

/-- One edge rank on a block, with a common bound `B ≥ θ` on the rank and `q ≥ |block|`. -/
theorem charge_blockRank_le {C₀ : ℝ}
    (hC₀ : ∀ (Q θ : ℕ) (c : Fin Q → ℕ), (((edgeRankFor Q θ c).charge c : ℕ) : ℝ) ≤
      C₀ * ((∑ i, c i : ℕ) : ℝ) * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
        Real.log (2 * Q) ^ 2)
    (hC₀pos : 0 < C₀) (c : α → ℕ) (t : SlotTree α) {θ B q : ℕ} (hθ : θ ≤ B)
    (hq : t.slots.length ≤ q) :
    (((blockRank c t θ).charge c : ℕ) : ℝ) ≤
      C₀ * ((t.slots.map c).sum : ℕ) * (B : ℝ) ^ (γ - 1) * Real.log (2 * q) ^ 2 := by
  have hγ : (0 : ℝ) ≤ γ - 1 := by have := Valiant.gamma_sub_two_pos; linarith
  have h1 := hC₀ t.slots.length θ fun i => c t.slots[i]
  rw [sum_getElem] at h1
  rw [blockRank, charge_rename]
  refine h1.trans ?_
  have hS : (0 : ℝ) ≤ ((t.slots.map c).sum : ℕ) := Nat.cast_nonneg _
  have hpos := length_slots_pos t
  have hrp : ((min θ (t.slots.length + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) ≤ (B : ℝ) ^ (γ - 1) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hγ
    exact_mod_cast (Nat.min_le_left _ _).trans hθ
  have hlog0 : 0 ≤ Real.log (2 * (t.slots.length : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ t.slots.length := by exact_mod_cast hpos
    linarith
  have hlog : Real.log (2 * (t.slots.length : ℝ)) ^ 2 ≤ Real.log (2 * (q : ℝ)) ^ 2 := by
    apply pow_le_pow_left₀ hlog0
    apply Real.log_le_log
    · have : (1 : ℝ) ≤ t.slots.length := by exact_mod_cast hpos
      linarith
    · have : (t.slots.length : ℝ) ≤ q := by exact_mod_cast hq
      linarith
  have h0 : (0 : ℝ) ≤ ((min θ (t.slots.length + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc C₀ * ((t.slots.map c).sum : ℕ) * ((min θ (t.slots.length + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
        Real.log (2 * (t.slots.length : ℝ)) ^ 2
      ≤ C₀ * ((t.slots.map c).sum : ℕ) * (B : ℝ) ^ (γ - 1) *
          Real.log (2 * (t.slots.length : ℝ)) ^ 2 := by
        gcongr
    _ ≤ C₀ * ((t.slots.map c).sum : ℕ) * (B : ℝ) ^ (γ - 1) * Real.log (2 * (q : ℝ)) ^ 2 := by
        gcongr

/-- The outputs of one node cost at most `2 C₀ (2K)^γ log²(2q) S`, where `S` is the cost of the
node's raw slots and `q` their number. -/
theorem charge_node_le {C₀ : ℝ}
    (hC₀ : ∀ (Q θ : ℕ) (c : Fin Q → ℕ), (((edgeRankFor Q θ c).charge c : ℕ) : ℝ) ≤
      C₀ * ((∑ i, c i : ℕ) : ℝ) * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
        Real.log (2 * Q) ^ 2)
    (hC₀pos : 0 < C₀) (K : ℕ) (c : α → ℕ) (l r : SlotTree α) :
    (((((List.range (2 * K)).map fun i => capGate K c l r (i + 1)).map
        fun f => f.charge c).sum : ℕ) : ℝ) ≤
      2 * C₀ * ((2 * K : ℕ) : ℝ) ^ γ * Real.log (2 * ((node l r).slots.length : ℝ)) ^ 2 *
        (((node l r).slots.map c).sum : ℕ) := by
  set q := (node l r).slots.length
  set S := (((node l r).slots.map c).sum : ℕ)
  set Lg := Real.log (2 * (q : ℝ)) ^ 2
  have hγ : (0 : ℝ) ≤ γ - 1 := by have := Valiant.gamma_sub_two_pos; linarith
  have hSv : ((node l r).slots.map c).sum = (l.slots.map c).sum + (r.slots.map c).sum := by
    simp [slots, List.map_append, List.sum_append]
  have hql : l.slots.length ≤ q := by simp [q, slots]
  have hqr : r.slots.length ≤ q := by simp [q, slots]
  -- each output
  have hgate : ∀ i ∈ List.range (2 * K), (((capGate K c l r (i + 1)).charge c : ℕ) : ℝ) ≤
      2 * C₀ * ((2 * K : ℕ) : ℝ) ^ (γ - 1) * Lg * S := by
    intro i hi
    rw [List.mem_range] at hi
    have e1 := charge_blockRank_le hC₀ hC₀pos c (node l r) (θ := i + 1) (B := 2 * K) (q := q)
      (by omega) le_rfl
    have e2 := charge_blockRank_le hC₀ hC₀pos c l (θ := i + 1 - K) (B := 2 * K) (q := q)
      (by omega) hql
    have e3 := charge_blockRank_le hC₀ hC₀pos c r (θ := i + 1 - K) (B := 2 * K) (q := q)
      (by omega) hqr
    have hcast : (((capGate K c l r (i + 1)).charge c : ℕ) : ℝ) =
        (((blockRank c (node l r) (i + 1)).charge c : ℕ) : ℝ) +
          (((blockRank c l (i + 1 - K)).charge c : ℕ) : ℝ) +
            (((blockRank c r (i + 1 - K)).charge c : ℕ) : ℝ) := by
      simp only [capGate, charge, Nat.cast_add]
      ring
    have hS' : (S : ℝ) = ((l.slots.map c).sum : ℕ) + ((r.slots.map c).sum : ℕ) := by
      simp only [S, hSv, Nat.cast_add]
    rw [hcast]
    have : 2 * C₀ * ((2 * K : ℕ) : ℝ) ^ (γ - 1) * Lg * S =
        C₀ * S * ((2 * K : ℕ) : ℝ) ^ (γ - 1) * Lg +
          (C₀ * ((l.slots.map c).sum : ℕ) * ((2 * K : ℕ) : ℝ) ^ (γ - 1) * Lg +
            C₀ * ((r.slots.map c).sum : ℕ) * ((2 * K : ℕ) : ℝ) ^ (γ - 1) * Lg) := by
      rw [hS']
      ring
    rw [this]
    linarith
  rw [Nat.cast_list_sum, List.map_map]
  refine (List.sum_le_length_nsmul _ (2 * C₀ * ((2 * K : ℕ) : ℝ) ^ (γ - 1) * Lg * S) ?_).trans ?_
  · intro y hy
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hgate i hi
  · rw [List.length_map, List.length_map, List.length_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      have hz : ((2 * 0 : ℕ) : ℝ) ^ γ = 0 := by
        rw [Nat.mul_zero, Nat.cast_zero]
        exact Real.zero_rpow (by have := Valiant.gamma_sub_two_pos; linarith)
      rw [hz]
      simp
    · have hpos : ((2 * K : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow : ((2 * K : ℕ) : ℝ) ^ γ = ((2 * K : ℕ) : ℝ) ^ (γ - 1) * ((2 * K : ℕ) : ℝ) := by
        rw [← Real.rpow_add_one hpos]
        congr 1
        ring
      rw [hpow]
      push_cast
      ring_nf
      exact le_rfl

/-- **Lemma 5, cost of a cap tree.** For every binary tree `t` of slots, every cap `K` and all
input costs `c`, the outputs `h = 1, …, 2K` of all nodes together cost at most
`C K^γ · height · log²(2Q) · S`, where `Q` is the number of slots and `S` their total cost. The
constant `C` is absolute. -/
theorem charge_capTree_le : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} (K : ℕ) (c : α → ℕ) (t : SlotTree α),
    ((((capTree K c t).map fun f => f.charge c).sum : ℕ) : ℝ) ≤
      C * (K : ℝ) ^ γ * t.height * Real.log (2 * (t.slots.length : ℝ)) ^ 2 *
        ((t.slots.map c).sum : ℕ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := charge_edgeRankFor_le
  refine ⟨2 * C₀ * 2 ^ γ, by positivity, fun {α} K c t => ?_⟩
  have hK0 : (0 : ℝ) ≤ (K : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2K : ((2 * K : ℕ) : ℝ) ^ γ = 2 ^ γ * (K : ℝ) ^ γ := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  induction t with
  | leaf a => simp [capTree_leaf, height]
  | node l r ihl ihr =>
    have hnode := charge_node_le hC₀ hC₀pos K c l r
    rw [h2K] at hnode
    set q := (node l r).slots.length
    have hql : l.slots.length ≤ q := by simp [q, slots]
    have hqr : r.slots.length ≤ q := by simp [q, slots]
    have hlogmono : ∀ t' : SlotTree α, t'.slots.length ≤ q →
        Real.log (2 * (t'.slots.length : ℝ)) ^ 2 ≤ Real.log (2 * (q : ℝ)) ^ 2 := by
      intro t' ht'
      have hpos := length_slots_pos t'
      have h1 : (1 : ℝ) ≤ t'.slots.length := by exact_mod_cast hpos
      have h2 : (t'.slots.length : ℝ) ≤ q := by exact_mod_cast ht'
      apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      exact Real.log_le_log (by linarith) (by linarith)
    have hLl := hlogmono l hql
    have hLr := hlogmono r hqr
    set Lg := Real.log (2 * (q : ℝ)) ^ 2
    set Ll := Real.log (2 * (l.slots.length : ℝ)) ^ 2
    set Lr := Real.log (2 * (r.slots.length : ℝ)) ^ 2
    have hLl0 : 0 ≤ Ll := sq_nonneg _
    have hLr0 : 0 ≤ Lr := sq_nonneg _
    set Sl : ℝ := (((l.slots.map c).sum : ℕ) : ℝ)
    set Sr : ℝ := (((r.slots.map c).sum : ℕ) : ℝ)
    have hSl : 0 ≤ Sl := Nat.cast_nonneg _
    have hSr : 0 ≤ Sr := Nat.cast_nonneg _
    have hSv : ((((node l r).slots.map c).sum : ℕ) : ℝ) = Sl + Sr := by
      simp [Sl, Sr, slots, List.map_append, List.sum_append]
    set hm : ℕ := max l.height r.height
    have hhl : (l.height : ℝ) ≤ hm := by exact_mod_cast le_max_left _ _
    have hhr : (r.height : ℝ) ≤ hm := by exact_mod_cast le_max_right _ _
    have hl0 : (0 : ℝ) ≤ l.height := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r.height := Nat.cast_nonneg _
    set A := 2 * C₀ * 2 ^ γ * (K : ℝ) ^ γ
    have hA : 0 ≤ A := by positivity
    rw [capTree_node, List.map_append, List.map_append, List.sum_append, List.sum_append,
      Nat.cast_add, Nat.cast_add]
    rw [hSv] at hnode ⊢
    have hheight : ((node l r).height : ℝ) = hm + 1 := by
      simp only [height, hm]
      push_cast
      ring
    rw [hheight]
    have e1 : 2 * C₀ * (2 ^ γ * (K : ℝ) ^ γ) * Lg * (Sl + Sr) = A * Lg * (Sl + Sr) := by
      simp only [A]; ring
    rw [e1] at hnode
    have e2 : 2 * C₀ * 2 ^ γ * (K : ℝ) ^ γ * l.height * Ll * Sl = A * (l.height * Ll) * Sl := by
      simp only [A]; ring
    have e3 : 2 * C₀ * 2 ^ γ * (K : ℝ) ^ γ * r.height * Lr * Sr = A * (r.height * Lr) * Sr := by
      simp only [A]; ring
    rw [e2] at ihl
    rw [e3] at ihr
    have hml : (l.height : ℝ) * Ll ≤ hm * Lg := mul_le_mul hhl hLl hLl0 (by positivity)
    have hmr : (r.height : ℝ) * Lr ≤ hm * Lg := mul_le_mul hhr hLr hLr0 (by positivity)
    have f1 : A * (l.height * Ll) * Sl ≤ A * (hm * Lg) * Sl := by gcongr
    have f2 : A * (r.height * Lr) * Sr ≤ A * (hm * Lg) * Sr := by gcongr
    calc _ ≤ A * Lg * (Sl + Sr) + (A * (hm * Lg) * Sl + A * (hm * Lg) * Sr) := by linarith
      _ = 2 * C₀ * 2 ^ γ * (K : ℝ) ^ γ * (hm + 1) * Lg * (Sl + Sr) := by simp only [A]; ring

/-! ### The balanced tree on a column -/

/-- The balanced cap-tree shape on a column of `Q ≥ 1` slots. -/
def balancedTree (Q : ℕ) (hQ : 0 < Q) : SlotTree (Fin Q) :=
  SlotTree.ofList (List.finRange Q) (List.ne_nil_of_length_pos (by simpa using hQ))

theorem slots_balancedTree (Q : ℕ) (hQ : 0 < Q) :
    (balancedTree Q hQ).slots = List.finRange Q :=
  slots_ofList _ _

/-- **The balanced tree has `O(log Q)` heights.** -/
theorem height_balancedTree_le {Q d : ℕ} (hQ : 0 < Q) (hd : Q ≤ 2 ^ d) :
    (balancedTree Q hQ).height ≤ d :=
  height_ofList_le d _ _ (by simpa using hd)

theorem raw_balancedTree (Q : ℕ) (hQ : 0 < Q) (m : Fin Q → Bool) :
    (balancedTree Q hQ).raw m = weight m := by
  rw [raw, slots_balancedTree, count_map_eq_sum, weight, Finset.card_filter, Fin.sum_univ_def]

/-- The root of the balanced tree passes up `min(weight, K)` marks: the retained count of a column
is its raw count capped at `K`, which is what the capped comparison reads on the raw column. -/
theorem count_capPass_balancedTree {K : ℕ} (hK : 1 ≤ K) (Q : ℕ) (hQ : 0 < Q) (m : Fin Q → Bool) :
    (capPass K m (balancedTree Q hQ)).count true = min (weight m) K := by
  rw [count_capPass hK, raw_balancedTree]

theorem sum_slots_balancedTree (Q : ℕ) (hQ : 0 < Q) (c : Fin Q → ℕ) :
    ((balancedTree Q hQ).slots.map c).sum = ∑ i, c i := by
  rw [slots_balancedTree, Fin.sum_univ_def]

/-- **Lemma 5, cap trees on a column.** Organize a column of `Q` raw slots as the balanced tree.
For every cap `K` and all input costs `c` with total `S`, the retained and emitted outputs of all
nodes together cost at most `C K^γ · d · log²(2Q) · S` whenever `Q ≤ 2^d`. So their multiplier
on the raw input costs is `K^γ` times a polylogarithmic factor in `Q`, uniformly in `Q` and
`K`. -/
theorem charge_capTree_balanced_le : ∃ C : ℝ, 0 < C ∧ ∀ (K Q d : ℕ) (hQ : 0 < Q)
    (c : Fin Q → ℕ), Q ≤ 2 ^ d →
    ((((capTree K c (balancedTree Q hQ)).map fun f => f.charge c).sum : ℕ) : ℝ) ≤
      C * (K : ℝ) ^ γ * d * Real.log (2 * (Q : ℝ)) ^ 2 * ((∑ i, c i : ℕ) : ℝ) := by
  obtain ⟨C, hC, h⟩ := charge_capTree_le
  refine ⟨C, hC, fun K Q d hQ c hd => ?_⟩
  have h1 := h K c (balancedTree Q hQ)
  rw [sum_slots_balancedTree, slots_balancedTree, List.length_finRange] at h1
  refine h1.trans ?_
  have hh : ((balancedTree Q hQ).height : ℝ) ≤ d := by
    exact_mod_cast height_balancedTree_le hQ hd
  have hK0 : (0 : ℝ) ≤ (K : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hS : (0 : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ Real.log (2 * (Q : ℝ)) ^ 2 := sq_nonneg _
  gcongr

/-! ### The capped comparison -/

/-- The capped comparison of a low column and a high column of `Q` slots with cap `K`: the outputs
`h = 1 - K, …, K` (entry `i` is `h = i + 1 - K`), each the signed rank
`[h ≤ min(u, K) - min(w, K)]` computed directly on the two raw columns by `signedRankFor`. -/
def cappedComparison (Q K : ℕ) (c : Fin Q ⊕ Fin Q → ℕ) : List (Formula (Fin Q ⊕ Fin Q)) :=
  (List.range (2 * K)).map fun i : ℕ => signedRankFor Q K ((i : ℤ) + 1 - K) c

/-- **Lemma 5, the capped comparison.** Entry `i` computes `[i + 1 - K ≤ min(u, K) - min(w, K)]`,
where `u` counts the ones of the low column and `w` the zeros of the high column. -/
theorem eval_cappedComparison (Q K : ℕ) (c : Fin Q ⊕ Fin Q → ℕ) (x : Fin Q ⊕ Fin Q → Bool) :
    (cappedComparison Q K c).map (fun f => f.eval x) = (List.range (2 * K)).map fun i : ℕ =>
      decide ((i : ℤ) + 1 - K ≤
        (min (weight (x ∘ Sum.inl)) K : ℤ) - (min (weight fun j => !x (Sum.inr j)) K : ℤ)) := by
  simp only [cappedComparison, List.map_map]
  exact List.map_congr_left fun i _ => eval_signedRankFor Q K _ c x

theorem count_range_lt (n a : ℕ) : ((List.range n).map fun i => decide (i < a)).count true =
    min a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    by_cases h : n < a
    · simp [h]
      omega
    · simp [h]
      omega

/-- The capped comparison conserves ones: its true outputs number `min(u, K) + (K - min(w, K))`,
the ones among the top `K` positions of the sorted low column (its marks) and of the sorted high
column (its non-marks) when `K ≤ Q`. -/
theorem count_cappedComparison (Q K : ℕ) (c : Fin Q ⊕ Fin Q → ℕ) (x : Fin Q ⊕ Fin Q → Bool) :
    ((cappedComparison Q K c).map fun f => f.eval x).count true =
      min (weight (x ∘ Sum.inl)) K + (K - min (weight fun j => !x (Sum.inr j)) K) := by
  rw [eval_cappedComparison, ← Nat.cast_min, ← Nat.cast_min]
  set a := min (weight (x ∘ Sum.inl)) K
  set b := min (weight fun j => !x (Sum.inr j)) K
  have ha : a ≤ K := Nat.min_le_right _ _
  have hb : b ≤ K := Nat.min_le_right _ _
  have hmap : ((List.range (2 * K)).map fun i : ℕ =>
      decide ((i : ℤ) + 1 - K ≤ (a : ℤ) - (b : ℤ))) =
        (List.range (2 * K)).map fun i => decide (i < a + K - b) := by
    apply List.map_congr_left
    intro i _
    rw [decide_eq_decide]
    omega
  rw [hmap, count_range_lt]
  omega

theorem charge_eq_zero_of_leaves {β : Type*} (c : β → ℕ) (f : Formula β) (h : f.leaves = 0) :
    f.charge c = 0 := by
  induction f with
  | var i => simp at h
  | const b => rfl
  | and f g ihf ihg =>
    simp only [leaves] at h
    simp [ihf (by omega), ihg (by omega)]
  | or f g ihf ihg =>
    simp only [leaves] at h
    simp [ihf (by omega), ihg (by omega)]

theorem smallestFormula_congr {β : Type*} [Fintype β] [DecidableEq β] {vars : List β}
    {hvars : ∀ a, a ∈ vars} {g g' : (β → Bool) → Bool} (hg : g = g')
    (h : ∃ f : Formula β, ∀ x, f.eval x = g x) (h' : ∃ f : Formula β, ∀ x, f.eval x = g' x) :
    smallestFormula vars hvars g h = smallestFormula vars hvars g' h' := by
  subst hg
  rfl

/-- If the signed rank is a constant function, the searched formula has no variable leaf. -/
theorem charge_signedRankFor_of_const {Q K : ℕ} {t : ℤ} (c : Fin Q ⊕ Fin Q → ℕ) (b : Bool)
    (hb : ∀ x, signedTarget Q K t x = b) : (signedRankFor Q K t c).charge c = 0 := by
  apply charge_eq_zero_of_leaves
  rw [signedRankFor, leaves_bestRename]
  have := leaves_smallestFormula_le (colVars Q) mem_colVars (signedTarget Q K t)
    (exists_formula_of_monotone _ (signedTarget_mono Q K t)) (f := .const b)
    (fun x => (hb x).symm)
  simp only [leaves] at this
  rw [signedRankGate]
  omega

/-- **Lemma 5, cost of the capped comparison.** For input costs `c` on the two columns with total
`S`, every output costs at most `C S K^(γ-1) log²(2Q)`, for every column height `Q` and every cap
`K` (a cap above `Q` caps nothing). -/
theorem charge_cappedComparison_le : ∃ C : ℝ, 0 < C ∧ ∀ (Q K : ℕ) (c : Fin Q ⊕ Fin Q → ℕ),
    ∀ f ∈ cappedComparison Q K c, ((f.charge c : ℕ) : ℝ) ≤
      C * ((∑ i, c i : ℕ) : ℝ) * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨C, hC, h⟩ := charge_signedRankFor_le
  refine ⟨C, hC, fun Q K c f hf => ?_⟩
  simp only [cappedComparison, List.mem_map, List.mem_range] at hf
  obtain ⟨i, hi, rfl⟩ := hf
  set t : ℤ := (i : ℤ) + 1 - K
  have ht1 : 1 - (K : ℤ) ≤ t := by simp only [t]; omega
  have ht2 : t ≤ K := by simp only [t]; omega
  have hγ : (0 : ℝ) ≤ γ - 1 := by have := Valiant.gamma_sub_two_pos; linarith
  have hS : (0 : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ C * ((∑ i, c i : ℕ) : ℝ) * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg K) (γ - 1)
    positivity
  rcases le_or_gt K Q with hKQ | hQK
  · exact h Q K t c hKQ ht1 ht2
  have hu : ∀ x : Fin Q ⊕ Fin Q → Bool, weight (x ∘ Sum.inl) ≤ Q := fun x => weight_le _
  have hw : ∀ x : Fin Q ⊕ Fin Q → Bool, weight (fun j => !x (Sum.inr j)) ≤ Q :=
    fun x => weight_le _
  by_cases htop : (Q : ℤ) < t
  · rw [charge_signedRankFor_of_const c false (fun x => by
      simp only [signedTarget, decide_eq_false_iff_not, not_le]
      have := hu x
      omega)]
    simpa using hpos
  by_cases hbot : t ≤ -(Q : ℤ)
  · rw [charge_signedRankFor_of_const c true (fun x => by
      simp only [signedTarget, decide_eq_true_eq]
      have := hw x
      omega)]
    simpa using hpos
  -- a cap above the column height caps nothing
  have htarget : signedTarget Q K t = signedTarget Q Q t := by
    funext x
    simp only [signedTarget]
    have := hu x
    have := hw x
    rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega),
      min_eq_left (by omega)]
  have hgate : signedRankFor Q K t c = signedRankFor Q Q t c := by
    simp only [signedRankFor, signedRankGate]
    rw [smallestFormula_congr htarget]
  rw [hgate]
  have hQ1 : 1 ≤ Q := by omega
  refine (h Q Q t c le_rfl (by omega) (by omega)).trans ?_
  have hrp : (Q : ℝ) ^ (γ - 1) ≤ (K : ℝ) ^ (γ - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hQK.le) hγ
  have hL : (0 : ℝ) ≤ Real.log (2 * Q) ^ 2 := sq_nonneg _
  gcongr

end ExplicitMajority
