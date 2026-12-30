import ExplicitMajority.Ranks.CapTree
import ExplicitMajority.Digits.RankFamily
import Mathlib.Data.Int.CardIntervalMod

/-!
# Ordered slots: slices, cyclic deals and the lane order

Manuscript §7.1 ("What happens to a rank") and §7.2 ("Lanes and their order"). A sorted list is a
sequence of ordered slots with its marks first, `markRun y n` (`y` marks, then `n` unmarked
positions).

* **Slices** (`sliceMarks`, `drop_markRun`, `slice_markRun`): the positions `[c₁, c₂)` of a
  sorted list form a sorted list with `min(y, c₂) − min(y, c₁)` marks.
* **Ranks forwarded, waiting and returned** (`forwardPart`, `waitPart`, `permPart`): at a pass the
  outputs, listed by rank, are split at fixed positions: the ranks through `W` go forward,
  `(W, V]` wait for the pass after next, and the rest are permanent. The pieces concatenate back to
  the outputs in order (`route_append`) and hold all their marks and positions (`count_route`,
  `length_route`). On a sorted list each piece is sorted (`route_markRun`); for outputs whose marks
  form an interval of ranks, as the survivors of a paired comparison do, each piece holds the
  marks of the intersected interval (`route_intervalList`).
* **Cyclic deals** (`dealMarks`): a sorted list with `y` marks dealt onto `g` residues, position `p`
  going to residue `p % g` as its entry `p / g`. Residue `t` receives `y / g + [t < y % g]` marks
  (`dealMarks_eq`), as a sorted list (`lt_dealMarks_iff`); the residues together receive all `y`
  marks (`sum_dealMarks`), and their counts decrease with `t` and differ by at most one
  (`dealMarks_antitone`, `dealMarks_spread`). For nested prefixes `y' ≤ y`, the extreme dealt counts
  differ by at most `(y − y')/g + 2` (`dealMarks_extreme`).
* **Actual bits decrease along the residue** (`dealBit_antitone`): on the low side a one is a mark;
  on the high side a one is a non-mark and the residues are dealt in reverse order. In both cases
  the bit at entry `k` can only drop as the residue grows.
* **Lane order** (`lane_order`, `corner_bound`): identical monotone wiring in every lane preserves
  the product order, so lanes between the two corner lanes stay between them, and any two lane
  counts differ by at most the corner distance.
-/

namespace ExplicitMajority

namespace Routing

open Finset Formula

/-! ### Slices of a sorted list -/

/-- The marks in the positions `[c₁, c₂)` of a sorted list with `y` marks (marks first). -/
def sliceMarks (y c₁ c₂ : ℕ) : ℕ := min y c₂ - min y c₁

theorem sliceMarks_add {y a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sliceMarks y a b + sliceMarks y b c = sliceMarks y a c := by
  unfold sliceMarks; omega

/-- The positions from `c` on of a sorted list form a sorted list. -/
theorem drop_markRun (a b c : ℕ) : (markRun a b).drop c = markRun (a - c) (b - (c - a)) := by
  rw [markRun, List.drop_append, List.drop_replicate, List.length_replicate, List.drop_replicate,
    markRun]

/-- **A slice of a sorted list is sorted**: positions `[c, c + d)` of `markRun y n` form the sorted
list with `sliceMarks y c (c + d)` marks. -/
theorem slice_markRun (y n c d : ℕ) :
    ((markRun y n).drop c).take d =
      markRun (sliceMarks y c (c + d)) (min (n - (c - y)) (d - (y - c))) := by
  rw [drop_markRun, take_markRun]
  congr 1
  unfold sliceMarks
  omega

/-! ### Ranks forwarded, waiting and returned -/

/-- At a pass, the outputs are listed by rank (rank `r` at position `r − 1`). The ranks through `W`
go forward to the next pass. -/
def forwardPart {β : Type*} (W : ℕ) (l : List β) : List β := l.take W

/-- The ranks `W + 1, …, V` wait for the pass after next. -/
def waitPart {β : Type*} (W V : ℕ) (l : List β) : List β := (l.drop W).take (V - W)

/-- The ranks above `V` are permanent. -/
def permPart {β : Type*} (V : ℕ) (l : List β) : List β := l.drop V

/-- **The routing is a split by fixed positions** (§7.1): for `W ≤ V`, the forwarded, waiting and
permanent pieces, concatenated, give back every output in order. -/
theorem route_append {β : Type*} {W V : ℕ} (h : W ≤ V) (l : List β) :
    forwardPart W l ++ waitPart W V l ++ permPart V l = l := by
  have hV : V = W + (V - W) := by omega
  rw [forwardPart, waitPart, permPart, List.append_assoc, hV, ← List.drop_drop, Nat.add_sub_cancel_left,
    List.take_append_drop, List.take_append_drop]

/-- The three pieces hold all the marks, and all the positions, of the outputs. -/
theorem count_route {W V : ℕ} (h : W ≤ V) (l : List Bool) :
    (forwardPart W l).count true + (waitPart W V l).count true + (permPart V l).count true =
      l.count true := by
  conv_rhs => rw [← route_append h l]
  rw [List.count_append, List.count_append]

theorem length_route {β : Type*} {W V : ℕ} (h : W ≤ V) (l : List β) :
    (forwardPart W l).length + (waitPart W V l).length + (permPart V l).length = l.length := by
  conv_rhs => rw [← route_append h l]
  rw [List.length_append, List.length_append]

/-- On a sorted list the three pieces are sorted lists, with `sliceMarks` marks each. -/
theorem route_markRun {W V : ℕ} (h : W ≤ V) (y n : ℕ) :
    forwardPart W (markRun y n) = markRun (sliceMarks y 0 W) (min n (W - y)) ∧
      waitPart W V (markRun y n) =
        markRun (sliceMarks y W V) (min (n - (W - y)) (V - W - (y - W))) ∧
      permPart V (markRun y n) = markRun (y - V) (n - (V - y)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [forwardPart, take_markRun]; congr 1; unfold sliceMarks; omega
  · rw [waitPart, drop_markRun, take_markRun]; congr 1; unfold sliceMarks; omega
  · rw [permPart, drop_markRun]

/-- Outputs over the ranks `1, …, R` whose marks are exactly the positions `[a, b)` (the ranks
`a + 1, …, b`), as for the survivors of a paired comparison. -/
def intervalList (a b R : ℕ) : List Bool := (List.range R).map fun i => decide (a ≤ i ∧ i < b)

theorem count_take_intervalList (a b R W : ℕ) :
    ((intervalList a b R).take W).count true = min b (min W R) - a := by
  rw [intervalList, ← List.map_take, List.take_range, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have : (List.filter ((fun x => x == true) ∘ fun i => decide (a ≤ i ∧ i < b))
      (List.range (min W R))).toFinset = Finset.Ico a (min b (min W R)) := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_apply,
      beq_iff_eq, decide_eq_true_eq, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem count_intervalList (a b R : ℕ) : (intervalList a b R).count true = min b R - a := by
  have h := count_take_intervalList a b R R
  rw [List.take_of_length_le (by simp [intervalList]), min_self] at h
  exact h

/-- **Routing an interval of marks**: the forwarded, waiting and permanent pieces of outputs whose
marks are the positions `[a, b)` hold the marks in `[a, b) ∩ [0, W)`, `[a, b) ∩ [W, V)` and
`[a, b) ∩ [V, R)`. -/
theorem route_intervalList {W V : ℕ} (h : W ≤ V) (a b R : ℕ) :
    (forwardPart W (intervalList a b R)).count true = min b (min W R) - a ∧
      (waitPart W V (intervalList a b R)).count true =
        (min b (min V R) - a) - (min b (min W R) - a) ∧
      (permPart V (intervalList a b R)).count true = (min b R - a) - (min b (min V R) - a) := by
  have hf := count_take_intervalList a b R W
  have hv := count_take_intervalList a b R V
  have ht := count_intervalList a b R
  have hroute := count_route h (intervalList a b R)
  have hfv : (forwardPart W (intervalList a b R)).count true +
      (waitPart W V (intervalList a b R)).count true =
      ((intervalList a b R).take V).count true := by
    rw [forwardPart, waitPart, ← List.count_append]
    congr 1
    have hV : V = W + (V - W) := by omega
    conv_rhs => rw [hV, List.take_add]
  rw [forwardPart] at hroute hfv ⊢
  refine ⟨hf, ?_, ?_⟩ <;> omega

/-! ### Cyclic deals -/

/-- A sorted list with `y` marks dealt cyclically onto `g` residues: the marks that residue `t`
receives (the positions `p < y` with `p % g = t`). -/
def dealMarks (y g t : ℕ) : ℕ := ((range y).filter fun p => p % g = t).card

/-- Residue `t < g` receives `y / g + [t < y % g]` marks. -/
theorem dealMarks_eq {g t : ℕ} (ht : t < g) (y : ℕ) :
    dealMarks y g t = y / g + if t < y % g then 1 else 0 := by
  have hg : 0 < g := by omega
  have h := Nat.count_modEq_card (b := y) hg t
  rw [Nat.mod_eq_of_lt ht] at h
  rw [← h, Nat.count_eq_card_filter_range, dealMarks]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.ModEq, Nat.mod_eq_of_lt ht]

/-- The residues together receive every mark. -/
theorem sum_dealMarks {g : ℕ} (hg : 0 < g) (y : ℕ) : ∑ t ∈ range g, dealMarks y g t = y := by
  unfold dealMarks
  rw [← card_eq_sum_card_fiberwise (fun p _ => mem_range.mpr (Nat.mod_lt p hg)), card_range]

/-- The dealt list of residue `t` is sorted: its entry `k` (position `t + k g`) holds a mark exactly
when `k < dealMarks y g t`. -/
theorem lt_dealMarks_iff {g t : ℕ} (ht : t < g) (y k : ℕ) :
    k < dealMarks y g t ↔ t + k * g < y := by
  rw [dealMarks_eq ht]
  have hy := Nat.div_add_mod y g
  have hr := Nat.mod_lt y (show 0 < g by omega)
  set q := y / g
  set r := y % g
  rcases lt_trichotomy k q with hk | hk | hk
  · have : (k + 1) * g ≤ q * g := Nat.mul_le_mul_right _ hk
    have : g * q = q * g := Nat.mul_comm g q
    constructor
    · intro _; nlinarith
    · intro _; split_ifs <;> omega
  · have hgq : g * q = q * g := Nat.mul_comm g q
    rw [hk]
    split_ifs with h <;> constructor <;> intro h' <;> omega
  · have : (q + 1) * g ≤ k * g := Nat.mul_le_mul_right _ hk
    have : g * q = q * g := Nat.mul_comm g q
    constructor
    · intro h'; split_ifs at h' <;> omega
    · intro h'; nlinarith

/-- The residue counts decrease with the residue. -/
theorem dealMarks_antitone {y g t t' : ℕ} (htt' : t ≤ t') (ht' : t' < g) :
    dealMarks y g t' ≤ dealMarks y g t := by
  rw [dealMarks_eq ht', dealMarks_eq (by omega)]
  split_ifs <;> omega

/-- **The residue counts of a cyclic deal differ by at most one.** -/
theorem dealMarks_spread {y g t t' : ℕ} (ht : t < g) (ht' : t' < g) :
    dealMarks y g t ≤ dealMarks y g t' + 1 := by
  rw [dealMarks_eq ht, dealMarks_eq ht']
  split_ifs <;> omega

/-- **Nested prefixes** (proof of Lemma "Lane order"): for `y' ≤ y`, the largest count dealt from
`y` and the smallest dealt from `y'` differ by at most `(y − y')/g + 2`. -/
theorem dealMarks_extreme {y y' g : ℕ} (h : y' ≤ y) (hg : 0 < g) :
    dealMarks y g 0 ≤ dealMarks y' g (g - 1) + (y - y') / g + 2 := by
  rw [dealMarks_eq hg, dealMarks_eq (by omega : g - 1 < g)]
  have hsplit : y = y' + (y - y') := by omega
  have hadd : y / g ≤ y' / g + (y - y') / g + 1 := by
    rw [hsplit, Nat.add_div hg]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> omega
  split_ifs <;> omega

/-- The actual bit at entry `k` of residue `t` of a cyclic deal of a sorted list with `y` marks.
Low side: a one is a mark, at position `t + k g`, so the bit is `[t + k g < y]`. High side: a one is
a non-mark and the residues are dealt in reverse order, position `g − 1 − t + k g`, so the bit is
`[y ≤ g − 1 − t + k g]`. -/
def dealBit (high : Bool) (y g t k : ℕ) : Bool :=
  if high then decide (y ≤ g - 1 - t + k * g) else decide (t + k * g < y)

/-- **Actual bits decrease along the residue**, on both sides (residues dealt in reverse order on
the high side). -/
theorem dealBit_antitone (high : Bool) (y g k : ℕ) {t t' : ℕ} (htt' : t ≤ t') (ht' : t' < g) :
    dealBit high y g t' k = true → dealBit high y g t k = true := by
  cases high <;> simp only [dealBit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> omega

/-! ### The lane order -/

/-- **Identical monotone wiring preserves the lane order**: if every bit of lane `x` is at most the
corresponding bit of lane `x'`, so is the value of every monotone formula. -/
theorem lane_order {α : Type*} {x x' : α → Bool} (h : ∀ a, x a = true → x' a = true)
    (f : Formula α) : f.eval x = true → f.eval x' = true :=
  eval_mono h f

theorem wt_mono {α : Type*} [Fintype α] {x x' : α → Bool} (h : ∀ a, x a = true → x' a = true) :
    wt x ≤ wt x' :=
  card_le_card fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact h a ha

/-- **Every lane lies between the corner lanes**: if all lanes lie between the corner lanes `lo`
and `hi` bit by bit, any two lane counts differ by at most the corner distance `wt hi − wt lo`. -/
theorem corner_bound {ι α : Type*} [Fintype α] (lane : ι → α → Bool) {lo hi : α → Bool}
    (hlo : ∀ i a, lo a = true → lane i a = true) (hhi : ∀ i a, lane i a = true → hi a = true)
    (i j : ι) : wt (lane i) ≤ wt (lane j) + (wt hi - wt lo) := by
  have h1 := wt_mono (hlo j)
  have h2 := wt_mono (hhi i)
  omega

end Routing

end ExplicitMajority
