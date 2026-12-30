import ExplicitMajority.Ranks.CapTree

/-!
# Cap trees with a cap at every node

A generalization of Lemma 5's cap trees (`Ranks/CapTree.lean`): `cap t` is the cap of the node at
the root of the subtree `t`, and each node merges the full lists its children pass up, keeps the
first `cap` positions and emits the rest. `CapsMono cap t` says that caps never increase toward the
root: every internal node has cap at least `1` and at most the cap of each child that is an
internal node. A constant cap `K ≥ 1` is Lemma 5 (`capsMono_const`, `vcapPass_const`).

This is the general operation; it is **not** the private-to-shared handoff of §7.1, where a
private root passes only its first `L` positions to the shared tree and keeps the rest as a
permanent tail (`Routing/Caps.lean`). Here a node with a smaller cap than its children receives
their full lists, so its emitted outputs depend on the children's caps.

* `vcapPass_eq_take`: under `CapsMono`, every subtree passes up the first `passCap` positions of the
  sorted list of its raw slots (`passCap` is the subtree's cap, `1` for a slot).
* `count_vcapPass_add_vcapEmits`: for any caps, the root's list and the lists emitted by all nodes
  hold every raw mark.
* `getD_vcapMerge_raw`: under `CapsMono`, output `h ≤ cap` of a node is `[h ≤ raw]` on the raw union
  of its slots (a child that is a node has cap at least the node's; a child that is a slot holds at
  most one mark).
* `eval_vcapGate`: every output `h ≤ K₁ + K₂` of a node, retained or emitted, is computed on the raw
  slots by (rawcap) with the children's pass caps `K₁, K₂`, each child tested against the other's
  cap: `[a₁ + a₂ ≥ h] ∧ [a₁ ≥ h − K₂] ∧ [a₂ ≥ h − K₁]`.
-/

namespace ExplicitMajority

namespace Routing

open Formula SlotTree

variable {α : Type*}

/-- Whether a slot tree is an internal node. -/
def IsNode : SlotTree α → Prop
  | .leaf _ => False
  | .node _ _ => True

/-- The cap under which a subtree passes its list up: its root node's cap, `1` for a slot. -/
def passCap (cap : SlotTree α → ℕ) : SlotTree α → ℕ
  | .leaf _ => 1
  | .node l r => cap (.node l r)

theorem passCap_node (cap : SlotTree α → ℕ) (l r : SlotTree α) :
    passCap cap (.node l r) = cap (.node l r) := rfl

/-- The list that the subtree `t` passes to its parent: a slot passes itself, a node the first
`cap` positions of the sorted merge of its children's lists. -/
def vcapPass (cap : SlotTree α → ℕ) (m : α → Bool) : SlotTree α → List Bool
  | .leaf a => [m a]
  | .node l r => (sortMarks (vcapPass cap m l ++ vcapPass cap m r)).take (cap (.node l r))

/-- The sorted merge at the node with children `l` and `r`; output `h` is its position `h`. -/
def vcapMerge (cap : SlotTree α → ℕ) (m : α → Bool) (l r : SlotTree α) : List Bool :=
  sortMarks (vcapPass cap m l ++ vcapPass cap m r)

/-- The lists emitted by the nodes of `t` (the excess of each node beyond its cap), root first. -/
def vcapEmits (cap : SlotTree α → ℕ) (m : α → Bool) : SlotTree α → List (List Bool)
  | .leaf _ => []
  | .node l r =>
      (vcapMerge cap m l r).drop (cap (.node l r)) :: (vcapEmits cap m l ++ vcapEmits cap m r)

/-- **Caps never increase toward the root**: every internal node has cap at least `1` and at most
the cap of each child that is an internal node. -/
def CapsMono (cap : SlotTree α → ℕ) : SlotTree α → Prop
  | .leaf _ => True
  | .node l r => 1 ≤ cap (.node l r) ∧ (IsNode l → cap (.node l r) ≤ passCap cap l) ∧
      (IsNode r → cap (.node l r) ≤ passCap cap r) ∧ CapsMono cap l ∧ CapsMono cap r

/-- A constant cap `K ≥ 1` (Lemma 5's cap trees) never increases toward the root. -/
theorem capsMono_const {K : ℕ} (hK : 1 ≤ K) (t : SlotTree α) : CapsMono (fun _ => K) t := by
  induction t with
  | leaf a => trivial
  | node l r ihl ihr =>
    refine ⟨hK, fun hl => ?_, fun hr => ?_, ihl, ihr⟩
    · cases l with
      | leaf a => exact hl.elim
      | node _ _ => exact le_rfl
    · cases r with
      | leaf a => exact hr.elim
      | node _ _ => exact le_rfl

/-- With a constant cap these are Lemma 5's cap trees. -/
theorem vcapPass_const (K : ℕ) (m : α → Bool) (t : SlotTree α) :
    vcapPass (fun _ => K) m t = capPass K m t := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp only [vcapPass, capPass, ihl, ihr]

theorem child_cases {cap : SlotTree α → ℕ} {K : ℕ} (c : SlotTree α)
    (h : IsNode c → K ≤ passCap cap c) :
    K ≤ passCap cap c ∨ (c.slots.length = 1 ∧ passCap cap c = 1) := by
  cases c with
  | leaf a => right; simp [slots, passCap]
  | node l r => left; exact h trivial

/-- Under `CapsMono` a subtree passes up a sorted list with `min(raw, passCap)` marks. -/
theorem vcapPass_eq (cap : SlotTree α → ℕ) (m : α → Bool) :
    ∀ t : SlotTree α, CapsMono cap t →
      vcapPass cap m t = markRun (min (t.raw m) (passCap cap t))
        (min t.slots.length (passCap cap t) - min (t.raw m) (passCap cap t))
  | .leaf a, _ => by cases ha : m a <;> simp [vcapPass, passCap, raw, slots, markRun, ha]
  | .node l r, ⟨hK, hl, hr, hml, hmr⟩ => by
    have ihl := vcapPass_eq cap m l hml
    have ihr := vcapPass_eq cap m r hmr
    have cl := child_cases l hl
    have cr := child_cases r hr
    have rl := raw_le_length m l
    have rr := raw_le_length m r
    rw [vcapPass, ihl, ihr, sortMarks_markRun_append, take_markRun, raw_node, passCap_node]
    simp only [slots, List.length_append]
    congr 1 <;> omega

/-- **What a node keeps.** If caps never increase toward the root, every subtree passes up the first
`passCap` positions of the sorted list of its raw slots. -/
theorem vcapPass_eq_take (cap : SlotTree α → ℕ) (m : α → Bool) (t : SlotTree α)
    (ht : CapsMono cap t) : vcapPass cap m t = (sortMarks (t.slots.map m)).take (passCap cap t) := by
  have h := raw_le_length m t
  rw [vcapPass_eq cap m t ht, sortMarks_eq, count_map_eq_raw, count_false_map, take_markRun]
  congr 1
  omega

/-- **Conservation, for any caps**: the root's list and the excesses of all nodes together hold
every raw mark. -/
theorem count_vcapPass_add_vcapEmits (cap : SlotTree α → ℕ) (m : α → Bool) (t : SlotTree α) :
    (vcapPass cap m t).count true + ((vcapEmits cap m t).map (List.count true)).sum = t.raw m := by
  induction t with
  | leaf a => simp [vcapPass, vcapEmits, raw, slots]
  | node l r ihl ihr =>
    have hsplit : ((vcapMerge cap m l r).take (cap (.node l r))).count true +
        ((vcapMerge cap m l r).drop (cap (.node l r))).count true =
        (vcapPass cap m l).count true + (vcapPass cap m r).count true := by
      rw [← List.count_append, List.take_append_drop, vcapMerge, sortMarks_eq, count_true_markRun,
        List.count_append]
    simp only [vcapPass, vcapEmits, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      raw_node]
    rw [← vcapMerge]
    omega

/-- Output `h ≥ 1` of a node is `[h ≤ min(a₁, K₁) + min(a₂, K₂)]`, with `a_i` the raw marks below
the children and `K_i` their pass caps. -/
theorem getD_vcapMerge (cap : SlotTree α → ℕ) (m : α → Bool) {l r : SlotTree α}
    (hl : CapsMono cap l) (hr : CapsMono cap r) {h : ℕ} (h1 : 1 ≤ h) :
    (vcapMerge cap m l r).getD (h - 1) false =
      decide (h ≤ min (l.raw m) (passCap cap l) + min (r.raw m) (passCap cap r)) := by
  rw [vcapMerge, vcapPass_eq cap m l hl, vcapPass_eq cap m r hr, sortMarks_markRun_append,
    getD_markRun, decide_eq_decide]
  omega

/-- **The retained outputs read the raw union**: under `CapsMono`, output `h` of a node with
`1 ≤ h ≤ cap` is `[h ≤ raw]` on the raw union of its slots, because a child that is a node has cap
at least the node's (`CapsMono` constrains only such children), and a child that is a slot passes
its one slot, holding at most one mark. -/
theorem getD_vcapMerge_raw (cap : SlotTree α → ℕ) (m : α → Bool) {l r : SlotTree α}
    (ht : CapsMono cap (.node l r)) {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ cap (.node l r)) :
    (vcapMerge cap m l r).getD (h - 1) false = decide (h ≤ (SlotTree.node l r).raw m) := by
  obtain ⟨_, hl, hr, hml, hmr⟩ := ht
  rw [getD_vcapMerge cap m hml hmr h1, raw_node, decide_eq_decide]
  have cl := child_cases l hl
  have cr := child_cases r hr
  have rl := raw_le_length m l
  have rr := raw_le_length m r
  omega

/-- Equation (rawcap) with the children's pass caps `K₁, K₂`: since
`min(a₁, K₁) + min(a₂, K₂) ≥ h` exactly when `a₁ + a₂ ≥ h`, `a₁ ≥ h − K₂` and `a₂ ≥ h − K₁` (for
`h ≤ K₁ + K₂`), the gate is `[a₁ + a₂ ≥ h] ∧ [a₁ ≥ h − K₂] ∧ [a₂ ≥ h − K₁]`, each edge rank
computed on its own block of raw slots. With equal caps this is Lemma 5's `capGate`. -/
def vcapGate (cap : SlotTree α → ℕ) (c : α → ℕ) (l r : SlotTree α) (h : ℕ) : Formula α :=
  .and (blockRank c (.node l r) h)
    (.and (blockRank c l (h - passCap cap r)) (blockRank c r (h - passCap cap l)))

/-- **Every output of a node, by (rawcap) on the raw slots**: for `1 ≤ h ≤ K₁ + K₂`, the gate gives
output `h` of the merge, whether it is retained (`h ≤ cap`) or emitted. -/
theorem eval_vcapGate (cap : SlotTree α → ℕ) (c : α → ℕ) (m : α → Bool) {l r : SlotTree α}
    (hl : CapsMono cap l) (hr : CapsMono cap r) {h : ℕ} (h1 : 1 ≤ h)
    (h2 : h ≤ passCap cap l + passCap cap r) :
    (vcapGate cap c l r h).eval m = (vcapMerge cap m l r).getD (h - 1) false := by
  rw [getD_vcapMerge cap m hl hr h1]
  simp only [vcapGate, Formula.eval, eval_blockRank, raw_node]
  rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
  omega

end Routing

end ExplicitMajority
