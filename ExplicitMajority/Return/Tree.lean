import ExplicitMajority.Return.Histogram

/-!
# The return tree of a block

Manuscript, §8.2 "Two stopping rules". A block of `q^s` positions is indexed by `s` base-`q`
digits (`Pos q s`). It is processed one coordinate at a time: along the first coordinate, each
line of `q` wires is fed to the digit operation, with its slots rotated by a common shift `r`, and
output `j` becomes the sub-block of digit `j` (`subWires`). After `t` steps a position carries a
word of `t` output digits with a histogram `h`; the two stopping tests (`stopTest`) decide, from
`h` alone, whether the suffix is returned position by position, sorted exactly, or processed
further.

* One step conserves the marks (`sum_wt_subWires`) and satisfies the weighted-square bound
  `Σ_j d_j y_j² ≤ y²` (`sum_d_sq_wt_subWires_le`), by the pairwise bound
  `Σ_j d_j a_{jv} a_{jv'} ≤ min(y_v², y_{v'}²) ≤ y_v y_{v'}` (`sum_mul_sq_le_of_indicators`).
* `returnNodes D A s rots t h w` is the return tree; each stopped node records its depth,
  histogram, kind and the wires of its slice. The moment inequality composes over the whole tree
  (`score_returnNodes`). The shape of the tree depends neither on the wires nor on the
  rotations (`shape_returnNodes`).
* Each stopped node satisfies its test (`histC_mul_le_of_indiv`, `sorted_returnShapes`), at most
  `N_h` nodes have depth `t` and histogram `h` (`count_returnNodes_le`), and at a sorted stop
  `C_h ≤ max(1, t) A` (`histC_le_of_sorted`, which assumes the cutoff `A ≥ 1`): for `t > 0`
  because the parent continued; at the root (`t = 0`) `C_h = 1`, and the root sorts only when
  `A ≤ C_h = 1`, so under `A ≥ 1` a sorted root has `A = C_h = 1`.
-/

namespace ExplicitMajority

open Formula

variable {q : ℕ}

/-! ### Lists of length `q` as functions on `Fin q` -/

theorem getD_mem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (dflt : α) :
    l.getD i dflt ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem list_sum_flatMap {α γ : Type*} [AddCommMonoid γ] (l : List α) (f : α → List γ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem consEquiv_pair {s : ℕ} (a : Fin q) (v : Fin s → Fin q) :
    (Fin.consEquiv fun _ : Fin (s + 1) => Fin q) (a, v) = Fin.cons a v := rfl

theorem count_true_map_eq_sum {α : Type*} (l : List α) (p : α → Bool) :
    (l.map p).count true = (l.map fun a => if p a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

theorem sum_map_eq_sum_fin {α M : Type*} [AddCommMonoid M] (l : List α) (dflt : α)
    (g : α → M) : (l.map g).sum = ∑ j : Fin l.length, g (l.getD j dflt) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show _ = ∑ j : Fin (l.length + 1), _
    rw [List.map_cons, List.sum_cons, ih, Fin.sum_univ_succ]
    simp

theorem sum_map_eq_sum_fin' {α M : Type*} [AddCommMonoid M] (l : List α) {n : ℕ}
    (hl : l.length = n) (dflt : α) (g : α → M) :
    (l.map g).sum = ∑ j : Fin n, g (l.getD j dflt) := by
  rw [sum_map_eq_sum_fin l dflt g]
  exact Fintype.sum_equiv (finCongr hl) _ _ fun j => rfl

theorem sum_zipWith_eq_sum_fin {α β M : Type*} [AddCommMonoid M] (F : α → β → M) (a : α)
    (b : β) : ∀ (n : ℕ) (l₁ : List α) (l₂ : List β), l₁.length = n → l₂.length = n →
      (List.zipWith F l₁ l₂).sum = ∑ j : Fin n, F (l₁.getD j a) (l₂.getD j b)
  | 0, [], [], _, _ => by simp
  | n + 1, x :: xs, y :: ys, h₁, h₂ => by
    rw [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      sum_zipWith_eq_sum_fin F a b n xs ys (by simpa using h₁) (by simpa using h₂)]
    simp
  | 0, _ :: _, _, h₁, _ => by simp at h₁
  | 0, [], _ :: _, _, h₂ => by simp at h₂
  | n + 1, [], _, h₁, _ => by simp at h₁
  | n + 1, _ :: _, [], _, h₂ => by simp at h₂

/-! ### Digit operations on `q` slots -/

namespace DigitOp

/-- Output `j` of a digit operation on `q` slots. -/
def f (D : DigitOp (Fin q)) (j : Fin q) : Formula (Fin q) := D.outs.getD j (.const false)

/-- The weight `d_j` of output `j`. -/
def d (D : DigitOp (Fin q)) (j : Fin q) : ℕ := D.ds.getD j 0

theorem length_outs_eq (D : DigitOp (Fin q)) : D.outs.length = q := by
  rw [D.length_outs, Fintype.card_fin]

theorem length_ds_eq (D : DigitOp (Fin q)) : D.ds.length = q := by
  rw [D.length_ds, length_outs_eq]

theorem one_le_d (D : DigitOp (Fin q)) (j : Fin q) : 1 ≤ D.d j := by
  apply D.one_le_ds
  exact getD_mem _ (by rw [length_ds_eq]; exact j.isLt) 0

/-- Conservation, output by output. -/
theorem sum_out (D : DigitOp (Fin q)) (v : Fin q → Bool) :
    ∑ j, (if (D.f j).eval v then 1 else 0) = wt v := by
  rw [← D.conserve v, count_true_map_eq_sum,
    sum_map_eq_sum_fin' D.outs D.length_outs_eq (.const false)]
  rfl

/-- Equation (digit), output by output. -/
theorem sum_d_out_le (D : DigitOp (Fin q)) (v : Fin q → Bool) :
    ∑ j, D.d j * (if (D.f j).eval v then 1 else 0) ≤ wt v ^ 2 := by
  refine le_of_eq_of_le ?_ (D.square v)
  rw [sum_zipWith_eq_sum_fin _ (.const false) 0 q D.outs D.ds D.length_outs_eq D.length_ds_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  show D.d j * (if (D.f j).eval v then 1 else 0) = if (D.f j).eval v then D.d j else 0
  cases (D.f j).eval v <;> simp

end DigitOp

/-! ### One coordinate step -/

/-- The positions of a block of depth `s`: words of `s` base-`q` digits. -/
abbrev Pos (q s : ℕ) := Fin s → Fin q

/-- The bits of a block whose wires are the formulas `w`, at the input `x`. -/
def bitsOf {s : ℕ} {β : Type*} (w : Pos q s → Formula β) (x : β → Bool) : Pos q s → Bool :=
  fun u => (w u).eval x

/-- **One coordinate step.** Along the first coordinate, slot `a` of the line through `v` reads
the wire at digit `a + r` (a common cyclic shift `r` of the slots); output `j` of the digit
operation becomes position `v` of the sub-block with digit `j`. -/
def subWires (D : DigitOp (Fin q)) (r : Fin q) {s : ℕ} {β : Type*}
    (w : Pos q (s + 1) → Formula β) (j : Fin q) : Pos q s → Formula β :=
  fun v => (D.f j).subst fun a => w (Fin.cons (a + r) v)

theorem bitsOf_subWires (D : DigitOp (Fin q)) (r : Fin q) {s : ℕ} {β : Type*}
    (w : Pos q (s + 1) → Formula β) (j : Fin q) (x : β → Bool) (v : Pos q s) :
    bitsOf (subWires D r w j) x v = (D.f j).eval fun a => bitsOf w x (Fin.cons (a + r) v) := by
  simp only [bitsOf, subWires, eval_subst]

theorem wt_eq_sum_ite {α : Type*} [Fintype α] (b : α → Bool) :
    wt b = ∑ u, if b u then 1 else 0 := by
  rw [wt, Finset.card_filter]

/-- A block of depth `s + 1` is the disjoint union of its lines along the first coordinate. -/
theorem wt_eq_sum_line [NeZero q] {s : ℕ} (b : Pos q (s + 1) → Bool) (r : Fin q) :
    wt b = ∑ v : Pos q s, wt fun a : Fin q => b (Fin.cons (a + r) v) := by
  rw [wt_eq_sum_ite, ← (Fin.consEquiv fun _ : Fin (s + 1) => Fin q).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wt_eq_sum_ite]
  exact Fintype.sum_equiv (Equiv.addRight r).symm _ _ fun a => by
    simp only [consEquiv_pair, Equiv.coe_addRight, Equiv.addRight_symm, neg_add_cancel_right]
    try rfl

/-- **Conservation of one step.** -/
theorem sum_wt_subWires [NeZero q] (D : DigitOp (Fin q)) (r : Fin q) {s : ℕ} {β : Type*}
    (w : Pos q (s + 1) → Formula β) (x : β → Bool) :
    ∑ j, wt (bitsOf (subWires D r w j) x) = wt (bitsOf w x) := by
  simp only [wt_eq_sum_ite (bitsOf (subWires D r w _) x), bitsOf_subWires]
  rw [Finset.sum_comm, wt_eq_sum_line _ r]
  exact Finset.sum_congr rfl fun v _ => D.sum_out _

/-- **The pairwise bound.** If the indicators `a j v ≤ 1` satisfy `Σ_j d_j a_{jv} ≤ y_v²` for
every `v`, then `Σ_j d_j (Σ_v a_{jv})² ≤ (Σ_v y_v)²`. -/
theorem sum_mul_sq_le_of_indicators {ι κ : Type*} [Fintype ι] [Fintype κ] (d : κ → ℕ)
    (a : κ → ι → ℕ) (ha : ∀ j v, a j v ≤ 1) (y : ι → ℕ) (hy : ∀ v, ∑ j, d j * a j v ≤ y v ^ 2) :
    ∑ j, d j * (∑ v, a j v) ^ 2 ≤ (∑ v, y v) ^ 2 := by
  have hl : ∑ j, d j * (∑ v, a j v) ^ 2 = ∑ v, ∑ v', ∑ j, d j * a j v * a j v' := by
    have e1 : ∀ j, d j * (∑ v, a j v) ^ 2 = ∑ v, ∑ v', d j * a j v * a j v' := by
      intro j
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
  have hr : (∑ v, y v) ^ 2 = ∑ v, ∑ v', y v * y v' := by
    rw [sq, Finset.sum_mul_sum]
  rw [hl, hr]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => ?_
  have h1 : ∑ j, d j * a j v * a j v' ≤ y v ^ 2 :=
    (Finset.sum_le_sum fun j _ => by
      have := ha j v'
      calc d j * a j v * a j v' ≤ d j * a j v * 1 := Nat.mul_le_mul_left _ this
        _ = d j * a j v := by ring).trans (hy v)
  have h2 : ∑ j, d j * a j v * a j v' ≤ y v' ^ 2 :=
    (Finset.sum_le_sum fun j _ => by
      have := ha j v
      calc d j * a j v * a j v' ≤ d j * 1 * a j v' :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = d j * a j v' := by ring).trans (hy v')
  rcases le_total (y v) (y v') with h | h
  · exact h1.trans (by rw [sq]; exact Nat.mul_le_mul_left _ h)
  · exact h2.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h)

/-- **The weighted-square bound of one step**, equation (digit) applied line by line. -/
theorem sum_d_sq_wt_subWires_le [NeZero q] (D : DigitOp (Fin q)) (r : Fin q) {s : ℕ}
    {β : Type*} (w : Pos q (s + 1) → Formula β) (x : β → Bool) :
    ∑ j, D.d j * wt (bitsOf (subWires D r w j) x) ^ 2 ≤ wt (bitsOf w x) ^ 2 := by
  simp only [wt_eq_sum_ite (bitsOf (subWires D r w _) x), bitsOf_subWires]
  rw [wt_eq_sum_line _ r]
  refine sum_mul_sq_le_of_indicators D.d _ (fun j v => by split_ifs <;> simp) _ fun v => ?_
  exact D.sum_d_out_le _

/-! ### The two stopping rules and the return tree -/

/-- The outcome of the stopping tests at a prefix. -/
inductive StopKind
  /-- Return the suffix positions individually. -/
  | indiv
  /-- Sort the suffix exactly and return its ranks. -/
  | sort
  /-- Process the next coordinate. -/
  | cont
  deriving DecidableEq

/-- **The two stopping rules** (manuscript §8.2) at a prefix of depth `t` with histogram `h` and
`s` unprocessed coordinates, so `L' = q^s`: if `C_h L' ≤ A`, return the suffix individually;
otherwise, if `C_h ≥ A`, sort it; otherwise continue. -/
def stopTest (d : Fin q → ℕ) (A : ℚ) (t s : ℕ) (h : Fin q → ℕ) : StopKind :=
  if histC d t h * (q : ℚ) ^ s ≤ A then .indiv else if A ≤ histC d t h then .sort else .cont

/-- A stopped node of the return tree: its depth, histogram, kind (`sorted`), number `rem` of
unprocessed coordinates (`L' = q^rem`) and the `q^rem` wires of its slice. -/
structure RNode (q : ℕ) (β : Type*) where
  /-- The number of processed coordinates `t`. -/
  depth : ℕ
  /-- The histogram `h` of the prefix. -/
  hist : Fin q → ℕ
  /-- `true` if the suffix is sorted exactly, `false` if returned individually. -/
  sorted : Bool
  /-- The number of unprocessed coordinates. -/
  rem : ℕ
  /-- The wires of the slice, numbered by `finFunctionFinEquiv`. -/
  wires : Fin (q ^ rem) → Formula β

/-- The marks of a node's slice at the input `x`. -/
def RNode.marks {β : Type*} (n : RNode q β) (x : β → Bool) : ℕ :=
  wt fun i => (n.wires i).eval x

/-- The shape of a node: depth, histogram, kind and remaining depth. -/
def RNode.shape {β : Type*} (n : RNode q β) : ℕ × (Fin q → ℕ) × Bool × ℕ :=
  (n.depth, n.hist, n.sorted, n.rem)

/-- The node that stops with the slice `w`. -/
def leafNode {β : Type*} (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ) (w : Pos q s → Formula β) :
    RNode q β :=
  ⟨t, h, b, s, fun i => w (finFunctionFinEquiv.symm i)⟩

@[simp] theorem leafNode_depth {β : Type*} (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ)
    (w : Pos q s → Formula β) : (leafNode t h b s w).depth = t := rfl
@[simp] theorem leafNode_hist {β : Type*} (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ)
    (w : Pos q s → Formula β) : (leafNode t h b s w).hist = h := rfl
@[simp] theorem leafNode_sorted {β : Type*} (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ)
    (w : Pos q s → Formula β) : (leafNode t h b s w).sorted = b := rfl
@[simp] theorem leafNode_rem {β : Type*} (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ)
    (w : Pos q s → Formula β) : (leafNode t h b s w).rem = s := rfl

theorem marks_leafNode {β : Type*} (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ)
    (w : Pos q s → Formula β) (x : β → Bool) : (leafNode t h b s w).marks x = wt (bitsOf w x) :=
  wt_comp_equiv finFunctionFinEquiv.symm (bitsOf w x)

/-- **The return tree.** At a prefix of depth `t` with histogram `h` and slice `w` (of `s`
unprocessed coordinates), apply the stopping tests; to continue, take one step with the rotation
`rots 0` and recurse into the `q` sub-blocks with the rotations `Fin.tail rots`. The rotation of a
depth is common to all its prefixes. -/
def returnNodes (D : DigitOp (Fin q)) (A : ℚ) {β : Type*} :
    (s : ℕ) → (Fin s → Fin q) → ℕ → (Fin q → ℕ) → (Pos q s → Formula β) → List (RNode q β)
  | 0, _, t, h, w => [leafNode t h (stopTest D.d A t 0 h == .sort) 0 w]
  | s + 1, rots, t, h, w =>
    match stopTest D.d A t (s + 1) h with
    | .indiv => [leafNode t h false (s + 1) w]
    | .sort => [leafNode t h true (s + 1) w]
    | .cont => (List.finRange q).flatMap fun j =>
        returnNodes D A s (Fin.tail rots) (t + 1) (bump h j) (subWires D (rots 0) w j)

/-- The shapes of the stopped nodes, computed without wires or rotations. -/
def returnShapes (d : Fin q → ℕ) (A : ℚ) :
    (s : ℕ) → ℕ → (Fin q → ℕ) → List (ℕ × (Fin q → ℕ) × Bool × ℕ)
  | 0, t, h => [(t, h, stopTest d A t 0 h == .sort, 0)]
  | s + 1, t, h =>
    match stopTest d A t (s + 1) h with
    | .indiv => [(t, h, false, s + 1)]
    | .sort => [(t, h, true, s + 1)]
    | .cont => (List.finRange q).flatMap fun j => returnShapes d A s (t + 1) (bump h j)

theorem returnNodes_succ (D : DigitOp (Fin q)) (A : ℚ) {β : Type*} (s : ℕ)
    (rots : Fin (s + 1) → Fin q) (t : ℕ) (h : Fin q → ℕ) (w : Pos q (s + 1) → Formula β) :
    returnNodes D A (s + 1) rots t h w =
      match stopTest D.d A t (s + 1) h with
      | .indiv => [leafNode t h false (s + 1) w]
      | .sort => [leafNode t h true (s + 1) w]
      | .cont => (List.finRange q).flatMap fun j =>
          returnNodes D A s (Fin.tail rots) (t + 1) (bump h j) (subWires D (rots 0) w j) := rfl

theorem returnShapes_succ (d : Fin q → ℕ) (A : ℚ) (s t : ℕ) (h : Fin q → ℕ) :
    returnShapes d A (s + 1) t h =
      match stopTest d A t (s + 1) h with
      | .indiv => [(t, h, false, s + 1)]
      | .sort => [(t, h, true, s + 1)]
      | .cont => (List.finRange q).flatMap fun j => returnShapes d A s (t + 1) (bump h j) := rfl

/-- **The node shapes depend neither on the input nor on the rotations**: the shapes (depth,
histogram, kind, remaining depth) of the stopped nodes are `returnShapes`. The nodes' wires, and so
the output formulas and their costs, do depend on the rotations. -/
theorem shape_returnNodes (D : DigitOp (Fin q)) (A : ℚ) {β : Type*} :
    ∀ (s : ℕ) (rots : Fin s → Fin q) (t : ℕ) (h : Fin q → ℕ) (w : Pos q s → Formula β),
      (returnNodes D A s rots t h w).map RNode.shape = returnShapes D.d A s t h
  | 0, _, t, h, w => rfl
  | s + 1, rots, t, h, w => by
    rw [returnNodes_succ, returnShapes_succ]
    cases stopTest D.d A t (s + 1) h
    · rfl
    · rfl
    · simp only [List.map_flatMap]
      congr 1
      funext j
      exact shape_returnNodes D A s _ (t + 1) (bump h j) _

theorem sum_finRange_map {M : Type*} [AddCommMonoid M] (g : Fin q → M) :
    ((List.finRange q).map g).sum = ∑ j, g j :=
  (Fin.sum_univ_def g).symm

/-- **The moment inequality composes** over the return tree: for every input, the stopped nodes
satisfy `Σ d_h · marks² ≤ d_{h₀} · |x|²`, whatever the rotations. -/
theorem score_returnNodes [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) {β : Type*}
    (x : β → Bool) :
    ∀ (s : ℕ) (rots : Fin s → Fin q) (t : ℕ) (h : Fin q → ℕ) (w : Pos q s → Formula β),
      ((returnNodes D A s rots t h w).map fun n => histWeight D.d n.hist * n.marks x ^ 2).sum ≤
        histWeight D.d h * wt (bitsOf w x) ^ 2
  | 0, _, t, h, w => by simp [returnNodes, marks_leafNode]
  | s + 1, rots, t, h, w => by
    rw [returnNodes_succ]
    cases stopTest D.d A t (s + 1) h
    · simp [marks_leafNode]
    · simp [marks_leafNode]
    · simp only [List.map_flatMap, list_sum_flatMap]
      calc ((List.finRange q).map fun j => ((returnNodes D A s (Fin.tail rots) (t + 1) (bump h j)
            (subWires D (rots 0) w j)).map fun n => histWeight D.d n.hist * n.marks x ^ 2).sum).sum
          ≤ ((List.finRange q).map fun j => histWeight D.d (bump h j) *
              wt (bitsOf (subWires D (rots 0) w j) x) ^ 2).sum :=
            List.sum_le_sum fun j _ => score_returnNodes D A x s _ (t + 1) (bump h j) _
        _ = histWeight D.d h * ∑ j, D.d j * wt (bitsOf (subWires D (rots 0) w j) x) ^ 2 := by
            rw [sum_finRange_map, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [histWeight_bump]
            ring
        _ ≤ histWeight D.d h * wt (bitsOf w x) ^ 2 :=
            Nat.mul_le_mul_left _ (sum_d_sq_wt_subWires_le D (rots 0) w x)

/-! ### What every stopped node satisfies -/

section Shapes

variable (d : Fin q → ℕ) (A : ℚ)

theorem depth_returnShapes :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∀ τ ∈ returnShapes d A s t h, τ.1 + τ.2.2.2 = t + s ∧ t ≤ τ.1
  | 0, t, h, τ, hτ => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    simp
  | s + 1, t, h, τ, hτ => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      have := depth_returnShapes s (t + 1) (bump h j) τ hj
      omega

theorem sum_hist_returnShapes :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∑ j, h j = t → ∀ τ ∈ returnShapes d A s t h, ∑ j, τ.2.1 j = τ.1
  | 0, t, h, hs, τ, hτ => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    exact hs
  | s + 1, t, h, hs, τ, hτ => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact hs
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact hs
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      exact sum_hist_returnShapes s (t + 1) (bump h j) (by rw [sum_bump, hs]) τ hj

/-- At an individual stop, `C_h L' ≤ A`. -/
theorem indiv_returnShapes :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∀ τ ∈ returnShapes d A s t h, τ.2.2.1 = false →
      histC d τ.1 τ.2.1 * (q : ℚ) ^ τ.2.2.2 ≤ A
  | 0, t, h, τ, hτ, hb => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    simp only [beq_eq_false_iff_ne, ne_eq] at hb
    simp only [stopTest] at hb ⊢
    split_ifs at hb with h1 h2
    · exact h1
    · exact absurd rfl hb
    · exact absurd (le_of_lt (lt_of_not_ge (by simpa using h1))) h2
  | s + 1, t, h, τ, hτ, hb => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp only [stopTest] at hst
      split_ifs at hst with h1
      exact h1
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp at hb
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      exact indiv_returnShapes s (t + 1) (bump h j) τ hj hb

/-- At a sorted stop, `A ≤ C_h`. -/
theorem sorted_returnShapes :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∀ τ ∈ returnShapes d A s t h, τ.2.2.1 = true →
      A ≤ histC d τ.1 τ.2.1
  | 0, t, h, τ, hτ, hb => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    simp only [beq_iff_eq] at hb
    simp only [stopTest] at hb
    split_ifs at hb with h1 h2
    exact h2
  | s + 1, t, h, τ, hτ, hb => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp at hb
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp only [stopTest] at hst
      split_ifs at hst with h1 h2
      exact h2
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      exact sorted_returnShapes s (t + 1) (bump h j) τ hj hb

theorem histC_pos {d : Fin q → ℕ} (hd : ∀ j, 1 ≤ d j) (t : ℕ) (h : Fin q → ℕ)
    (hs : ∑ j, h j = t) : 0 < histC d t h := by
  have h1 := one_le_numWords t h hs
  have h2 := histWeight_pos hd h
  unfold histC
  positivity

theorem lt_of_cont {t s : ℕ} {h : Fin q → ℕ} (hst : stopTest d A t s h = .cont) :
    histC d t h < A ∧ A < histC d t h * (q : ℚ) ^ s := by
  simp only [stopTest] at hst
  split_ifs at hst with h1 h2
  exact ⟨lt_of_not_ge h2, lt_of_not_ge h1⟩

/-- At a sorted stop `C_h ≤ max(1, t) A`: by the precondition at the current prefix, which holds
at the root and passes to the children of a prefix that continued. -/
theorem sorted_le_returnShapes (hd : ∀ j, 1 ≤ d j) :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∑ j, h j = t → histC d t h ≤ max 1 (t : ℚ) * A →
      ∀ τ ∈ returnShapes d A s t h, τ.2.2.1 = true → histC d τ.1 τ.2.1 ≤ max 1 (τ.1 : ℚ) * A
  | 0, t, h, _, hpre, τ, hτ, _ => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    exact hpre
  | s + 1, t, h, hs, hpre, τ, hτ, hb => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      simp at hb
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact hpre
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      have hlt := (lt_of_cont d A hst).1
      have hpos := histC_pos hd t h hs
      refine sorted_le_returnShapes hd s (t + 1) (bump h j) (by rw [sum_bump, hs]) ?_ τ hj hb
      have := histC_bump_le hd t h hs j
      have hA : 0 < A := hpos.trans hlt
      calc histC d (t + 1) (bump h j) ≤ (t + 1) * histC d t h := this
        _ ≤ (t + 1) * A := by
            apply mul_le_mul_of_nonneg_left hlt.le
            positivity
        _ = max 1 ((t + 1 : ℕ) : ℚ) * A := by
            push_cast
            rw [max_eq_right (by linarith [(Nat.cast_nonneg t : (0 : ℚ) ≤ t)])]

/-- At a stop below the root, the parent continued: `q^t / C_h ≤ q · d_max · q^{t+s} / A`, the
bound used for the cost of individual stops. -/
theorem parent_returnShapes (hd : ∀ j, 1 ≤ d j) (dm : ℕ) (hdm : ∀ j, d j ≤ dm) :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∑ j, h j = t →
      (1 ≤ t → (q : ℚ) ^ t / histC d t h ≤ q * dm * (q : ℚ) ^ (t + s) / A) →
      ∀ τ ∈ returnShapes d A s t h, 1 ≤ τ.1 →
        (q : ℚ) ^ τ.1 / histC d τ.1 τ.2.1 ≤ q * dm * (q : ℚ) ^ (t + s) / A
  | 0, t, h, _, hpre, τ, hτ, h1 => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    exact hpre h1
  | s + 1, t, h, hs, hpre, τ, hτ, h1 => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact hpre h1
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact hpre h1
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      have hcont := lt_of_cont d A hst
      have hC := histC_pos hd t h hs
      have hA : 0 < A := hC.trans hcont.1
      have hge := histC_bump_ge hd t h hs j
      have hdj : (d j : ℚ) ≤ dm := by exact_mod_cast hdm j
      have hdj1 : (1 : ℚ) ≤ d j := by exact_mod_cast hd j
      have hq : (0 : ℚ) < q := by
        have : 0 < q := Nat.pos_of_ne_zero fun hq => by subst hq; exact j.elim0
        exact_mod_cast this
      have hchild := histC_pos hd (t + 1) (bump h j) (by rw [sum_bump, hs])
      have key := parent_returnShapes hd dm hdm s (t + 1) (bump h j) (by rw [sum_bump, hs])
        (fun _ => by
          -- q^{t+1} / C_child ≤ q^{t+1} d_j / C_h < q^{t+1} d_m q^{s+1} / A
          have e1 : (q : ℚ) ^ (t + 1) / histC d (t + 1) (bump h j) ≤
              (q : ℚ) ^ (t + 1) * d j / histC d t h := by
            rw [div_le_div_iff₀ hchild hC]
            have : histC d t h ≤ histC d (t + 1) (bump h j) * d j := by
              rwa [div_le_iff₀ (by linarith)] at hge
            nlinarith [pow_pos hq (t + 1)]
          have e2 : (q : ℚ) ^ (t + 1) * d j / histC d t h ≤
              (q : ℚ) ^ (t + 1) * dm / histC d t h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdj (by positivity)) hC.le
          have e3 : (q : ℚ) ^ (t + 1) * dm / histC d t h ≤
              q * dm * (q : ℚ) ^ (t + 1 + s) / A := by
            rw [div_le_div_iff₀ hC hA]
            have hdm0 : (0 : ℚ) ≤ dm := by positivity
            have : (q : ℚ) ^ (t + 1) * dm * A ≤
                (q : ℚ) ^ (t + 1) * dm * (histC d t h * (q : ℚ) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left hcont.2.le (by positivity)
            calc (q : ℚ) ^ (t + 1) * dm * A
                ≤ (q : ℚ) ^ (t + 1) * dm * (histC d t h * (q : ℚ) ^ (s + 1)) := this
              _ = q * dm * (q : ℚ) ^ (t + 1 + s) * histC d t h := by ring
          exact e1.trans (e2.trans e3))
        τ hj h1
      rwa [show t + 1 + s = t + (s + 1) by omega] at key

/-- The number of words `u` of length `n` with `h + hist u = h'`. -/
def extWords (n : ℕ) (h h' : Fin q → ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin n → Fin q => ∀ j, h j + hist u j = h' j).card

theorem extWords_zero_hist (n : ℕ) (h' : Fin q → ℕ) : extWords n 0 h' = numWords n h' := by
  simp only [extWords, numWords, Pi.zero_apply, zero_add]
  congr 1
  ext u
  simp [funext_iff]

theorem extWords_zero_self (h : Fin q → ℕ) : extWords 0 h h = 1 := by
  have : (Finset.univ.filter fun u : Fin 0 → Fin q => ∀ j, h j + hist u j = h j) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro u _ j
    simp [hist]
  rw [extWords, this, Finset.card_univ]
  simp

theorem extWords_succ (n : ℕ) (h h' : Fin q → ℕ) :
    extWords (n + 1) h h' = ∑ j, extWords n (bump h j) h' := by
  simp only [extWords, Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
  have hcons : (Fin.consEquiv fun _ : Fin (n + 1) => Fin q) (j, u) = Fin.cons j u := rfl
  rw [hcons, hist_cons]
  congr 1
  apply propext
  refine forall_congr' fun k => ?_
  simp only [bump]
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self]
    constructor <;> intro h1 <;> omega
  · simp only [Function.update_of_ne hk]

/-- At most the words that extend the current prefix to `(t', h')` stop there. -/
theorem count_returnShapes_le :
    ∀ (s t : ℕ) (h : Fin q → ℕ) (t' : ℕ) (h' : Fin q → ℕ), t ≤ t' →
      ((returnShapes d A s t h).filter fun τ => τ.1 = t' ∧ τ.2.1 = h').length ≤
        extWords (t' - t) h h'
  | 0, t, h, t', h', ht => by
    simp only [returnShapes, List.filter_cons, List.filter_nil]
    split_ifs with hc
    · simp only [decide_eq_true_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [extWords_zero_self]
    · simp
  | s + 1, t, h, t', h', ht => by
    rw [returnShapes_succ]
    cases hst : stopTest d A t (s + 1) h
    · simp only [List.filter_cons, List.filter_nil]
      split_ifs with hc
      · simp only [decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp [extWords_zero_self]
      · simp
    · simp only [List.filter_cons, List.filter_nil]
      split_ifs with hc
      · simp only [decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp [extWords_zero_self]
      · simp
    · simp only [List.filter_flatMap, List.length_flatMap, sum_finRange_map]
      rcases Nat.eq_or_lt_of_le ht with heq | hlt
      · subst heq
        refine le_of_eq_of_le ?_ (Nat.zero_le _)
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro τ hτ hc
        have := (depth_returnShapes d A s (t + 1) (bump h j) τ hτ).2
        simp only [decide_eq_true_eq] at hc
        omega
      · rw [show t' - t = (t' - (t + 1)) + 1 by omega, extWords_succ]
        exact Finset.sum_le_sum fun j _ => count_returnShapes_le s (t + 1) (bump h j) t' h' hlt

end Shapes

/-! ### The statements for the stopped nodes of a block -/

theorem mem_shape {β : Type*} {D : DigitOp (Fin q)} {A : ℚ} {s : ℕ} {rots : Fin s → Fin q}
    {t : ℕ} {h : Fin q → ℕ} {w : Pos q s → Formula β} {n : RNode q β}
    (hn : n ∈ returnNodes D A s rots t h w) : n.shape ∈ returnShapes D.d A s t h := by
  rw [← shape_returnNodes D A s rots t h w]
  exact List.mem_map_of_mem hn

/-- **At an individual stop `C_h L' ≤ A`.** -/
theorem histC_mul_le_of_indiv {β : Type*} (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ)
    (rots : Fin S → Fin q) (w : Pos q S → Formula β) (n : RNode q β)
    (hn : n ∈ returnNodes D A S rots 0 0 w) (hb : n.sorted = false) :
    histC D.d n.depth n.hist * (q : ℚ) ^ n.rem ≤ A :=
  indiv_returnShapes D.d A S 0 0 n.shape (mem_shape hn) hb

/-- **At a sorted stop `C_h ≤ max(1, t) A`** (manuscript: one digit changes `C` by a factor at
most `t`, and for `t > 0` the parent continued). At the root `C_h = 1`; the root sorts only when
`A ≤ 1`, so under the hypothesis `A ≥ 1` a sorted root has `A = C_h = 1`. -/
theorem histC_le_of_sorted {β : Type*} (D : DigitOp (Fin q)) (A : ℚ) (hA : 1 ≤ A) (S : ℕ)
    (rots : Fin S → Fin q) (w : Pos q S → Formula β) (n : RNode q β)
    (hn : n ∈ returnNodes D A S rots 0 0 w) (hb : n.sorted = true) :
    histC D.d n.depth n.hist ≤ max 1 (n.depth : ℚ) * A := by
  refine sorted_le_returnShapes D.d A D.one_le_d S 0 0 (by simp) ?_ n.shape (mem_shape hn) hb
  have h0 : histC D.d 0 0 = 1 := by
    simp [histC, numWords_zero (0 : Fin q → ℕ) rfl, histWeight]
  rw [h0]
  simpa using hA

/-- **At most `N_h` stopped nodes have depth `t` and histogram `h`.** -/
theorem count_returnNodes_le {β : Type*} (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ)
    (rots : Fin S → Fin q) (w : Pos q S → Formula β) (t : ℕ) (h : Fin q → ℕ) :
    ((returnNodes D A S rots 0 0 w).filter fun n => n.depth = t ∧ n.hist = h).length ≤
      numWords t h := by
  have := count_returnShapes_le D.d A S 0 0 t h (Nat.zero_le t)
  rw [Nat.sub_zero, extWords_zero_hist, ← shape_returnNodes D A S rots 0 0 w, List.filter_map,
    List.length_map] at this
  exact this

theorem depth_add_rem {β : Type*} {D : DigitOp (Fin q)} {A : ℚ} {S : ℕ} {rots : Fin S → Fin q}
    {w : Pos q S → Formula β} {n : RNode q β} (hn : n ∈ returnNodes D A S rots 0 0 w) :
    n.depth + n.rem = S := by
  have := (depth_returnShapes D.d A S 0 0 n.shape (mem_shape hn)).1
  simpa [RNode.shape] using this

theorem sum_hist_node {β : Type*} {D : DigitOp (Fin q)} {A : ℚ} {S : ℕ} {rots : Fin S → Fin q}
    {w : Pos q S → Formula β} {n : RNode q β} (hn : n ∈ returnNodes D A S rots 0 0 w) :
    ∑ j, n.hist j = n.depth :=
  sum_hist_returnShapes D.d A S 0 0 (by simp) n.shape (mem_shape hn)

end ExplicitMajority
