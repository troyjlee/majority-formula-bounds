import ExplicitMajority.Ranks.CapTree

/-!
# Private and shared caps

Manuscript §7.1: "Each source gets a private cap tree. … A private root contributes ranks through
the common cap to a shared cap tree on its sign. All private and shared excesses are permanent. A
shared node and the final signed comparison can again use the raw union of their source blocks in
(rawcap), because every private cap is at least the common cap."

The shared tree is a binary tree `G : SlotTree ι` whose leaves are the sources. Source `s` has a
private cap tree `src s` over its raw slots, with the private cap `K s` (Lemma 5's `capPass`). Its
root's list is split at the common cap `L`: the first `L` positions (`clipPass`) enter the shared
tree, and the ranks beyond `L` (`clipTail`) form a permanent list. The shared tree passes the first
`L` positions of each merge (`sharedPass`, `sharedMerge`) and emits the rest (`sharedEmits`).
`bindTree src G` is the slot tree obtained by grafting each source's private tree at its leaf: its
raw slots are those of all sources.

* `sharedPass_eq_take`: if every private cap is at least `L ≥ 1`, every shared subtree passes up
  the first `L` positions of the sorted list of the raw slots of its sources; the shared root keeps
  the first `L` of the sorted raw union, so the final signed comparison sees `min(raw, L)` on each
  sign (`count_sharedPass`).
* `eval_shared_capGate`: output `h ≤ 2L` of a shared node, retained or emitted, is Lemma 5's
  (rawcap) gate with cap `L` on the raw union of the source blocks below its two children.
* `count_shared_conserve`: for any caps, the shared root, the shared excesses, and every source's
  tail beyond `L` and private excesses together hold every raw mark.
-/

namespace ExplicitMajority

namespace Routing

open Formula SlotTree

variable {α ι : Type*}

/-- Graft each source's private tree at its leaf of the shared tree. -/
def bindTree (src : ι → SlotTree α) : SlotTree ι → SlotTree α
  | .leaf s => src s
  | .node l r => .node (bindTree src l) (bindTree src r)

theorem raw_bindTree (src : ι → SlotTree α) (m : α → Bool) :
    ∀ G : SlotTree ι, (bindTree src G).raw m = (G.slots.map fun s => (src s).raw m).sum
  | .leaf s => by simp [bindTree, slots]
  | .node l r => by
    rw [bindTree, raw_node, raw_bindTree src m l, raw_bindTree src m r]
    simp [slots, List.map_append, List.sum_append]

section Shared

variable (K : ι → ℕ) (L : ℕ) (src : ι → SlotTree α) (m : α → Bool)

/-- What source `s` contributes to the shared tree: the first `L` positions of its private root's
list (its ranks through the common cap). -/
def clipPass (s : ι) : List Bool := (capPass (K s) m (src s)).take L

/-- The ranks of source `s`'s private root beyond the common cap: a permanent list. -/
def clipTail (s : ι) : List Bool := (capPass (K s) m (src s)).drop L

/-- The list a shared subtree passes up: a source passes its clipped list, a shared node the first
`L` positions of the sorted merge of its children's lists. -/
def sharedPass : SlotTree ι → List Bool
  | .leaf s => clipPass K L src m s
  | .node l r => (sortMarks (sharedPass l ++ sharedPass r)).take L

/-- The sorted merge at the shared node with children `l` and `r`; output `h` is its position
`h`. -/
def sharedMerge (l r : SlotTree ι) : List Bool :=
  sortMarks (sharedPass K L src m l ++ sharedPass K L src m r)

/-- The lists emitted by the shared nodes (their excesses beyond `L`), the root first. -/
def sharedEmits : SlotTree ι → List (List Bool)
  | .leaf _ => []
  | .node l r => (sharedMerge K L src m l r).drop L :: (sharedEmits l ++ sharedEmits r)

/-- A source with private cap at least `L ≥ 1` contributes a sorted list with `min(raw, L)` marks:
the first `L` positions of the sorted list of its raw slots. -/
theorem clipPass_eq {s : ι} (hL : 1 ≤ L) (hKL : L ≤ K s) :
    clipPass K L src m s = markRun (min ((src s).raw m) L)
      (min (src s).slots.length L - min ((src s).raw m) L) := by
  have hr := raw_le_length m (src s)
  rw [clipPass, capPass_eq (le_trans hL hKL), take_markRun]
  congr 1 <;> omega

/-- Every shared subtree passes up a sorted list with `min(raw, L)` marks, `raw` counting the marks
of all its sources. -/
theorem sharedPass_eq (hL : 1 ≤ L) :
    ∀ G : SlotTree ι, (∀ s ∈ G.slots, L ≤ K s) →
      sharedPass K L src m G = markRun (min ((bindTree src G).raw m) L)
        (min (bindTree src G).slots.length L - min ((bindTree src G).raw m) L)
  | .leaf s, hK => clipPass_eq K L src m hL (hK s (by simp [slots]))
  | .node l r, hK => by
    have ihl := sharedPass_eq hL l fun s hs => hK s (by simp [slots, hs])
    have ihr := sharedPass_eq hL r fun s hs => hK s (by simp [slots, hs])
    have rl := raw_le_length m (bindTree src l)
    have rr := raw_le_length m (bindTree src r)
    rw [sharedPass, ihl, ihr, sortMarks_markRun_append, take_markRun, bindTree, raw_node]
    simp only [slots, List.length_append]
    congr 1 <;> omega

/-- **Private and shared caps, what the shared tree keeps.** If every private cap is at least the
common cap `L ≥ 1`, every shared subtree passes up the first `L` positions of the sorted list of
the raw slots of its sources: the shared root keeps the first `L` of the sorted raw union. -/
theorem sharedPass_eq_take (hL : 1 ≤ L) (G : SlotTree ι) (hK : ∀ s ∈ G.slots, L ≤ K s) :
    sharedPass K L src m G = (sortMarks ((bindTree src G).slots.map m)).take L := by
  have h := raw_le_length m (bindTree src G)
  rw [sharedPass_eq K L src m hL G hK, sortMarks_eq, count_map_eq_raw, count_false_map,
    take_markRun]
  congr 1
  omega

/-- The final signed comparison sees `min(raw, L)` marks of each sign. -/
theorem count_sharedPass (hL : 1 ≤ L) (G : SlotTree ι) (hK : ∀ s ∈ G.slots, L ≤ K s) :
    (sharedPass K L src m G).count true = min ((bindTree src G).raw m) L := by
  rw [sharedPass_eq K L src m hL G hK, count_true_markRun]

/-- Output `h ≥ 1` of a shared node is `[h ≤ min(a₁, L) + min(a₂, L)]`, with `a_i` the raw marks of
the sources below its children. -/
theorem getD_sharedMerge (hL : 1 ≤ L) {l r : SlotTree ι} (hl : ∀ s ∈ l.slots, L ≤ K s)
    (hr : ∀ s ∈ r.slots, L ≤ K s) {h : ℕ} (h1 : 1 ≤ h) :
    (sharedMerge K L src m l r).getD (h - 1) false =
      decide (h ≤ min ((bindTree src l).raw m) L + min ((bindTree src r).raw m) L) := by
  rw [sharedMerge, sharedPass_eq K L src m hL l hl, sharedPass_eq K L src m hL r hr,
    sortMarks_markRun_append, getD_markRun, decide_eq_decide]
  omega

/-- **A shared node reads the raw union** (§7.1): for `1 ≤ h ≤ 2L`, output `h` of a shared node,
retained (`h ≤ L`) or emitted, is Lemma 5's (rawcap) gate with cap `L` on the raw slots of the
sources below its two children, because every private cap is at least `L`. -/
theorem eval_shared_capGate (c : α → ℕ) (hL : 1 ≤ L) {l r : SlotTree ι}
    (hl : ∀ s ∈ l.slots, L ≤ K s) (hr : ∀ s ∈ r.slots, L ≤ K s) {h : ℕ} (h1 : 1 ≤ h)
    (h2 : h ≤ 2 * L) :
    (capGate L c (bindTree src l) (bindTree src r) h).eval m =
      (sharedMerge K L src m l r).getD (h - 1) false := by
  rw [eval_capGate_raw h2, getD_sharedMerge K L src m hL hl hr h1]

/-- **Conservation, for any caps**: the shared root's list, the shared excesses, and for every
source its tail beyond the common cap and its private excesses together hold every raw mark. -/
theorem count_shared_conserve (G : SlotTree ι) :
    (sharedPass K L src m G).count true + ((sharedEmits K L src m G).map (List.count true)).sum +
        (G.slots.map fun s => (clipTail K L src m s).count true +
          ((capEmits (K s) m (src s)).map (List.count true)).sum).sum =
      (bindTree src G).raw m := by
  induction G with
  | leaf s =>
    have h1 := count_capPass_add_capEmits (K s) m (src s)
    have h2 : (clipPass K L src m s).count true + (clipTail K L src m s).count true =
        (capPass (K s) m (src s)).count true := by
      rw [clipPass, clipTail, ← List.count_append, List.take_append_drop]
    simp only [sharedPass, sharedEmits, slots, bindTree, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  | node l r ihl ihr =>
    have hsplit : ((sharedMerge K L src m l r).take L).count true +
        ((sharedMerge K L src m l r).drop L).count true =
        (sharedPass K L src m l).count true + (sharedPass K L src m r).count true := by
      rw [← List.count_append, List.take_append_drop, sharedMerge, sortMarks_eq,
        count_true_markRun, List.count_append]
    simp only [sharedPass, sharedEmits, slots, bindTree, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, raw_node]
    rw [← sharedMerge]
    omega

end Shared

end Routing

end ExplicitMajority
