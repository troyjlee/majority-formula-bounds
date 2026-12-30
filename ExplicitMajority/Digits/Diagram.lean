import ExplicitMajority.Digits.RankFamily

/-!
# Ranks from diagrams

Manuscript, §8.3 "Ranks from diagrams". Split the inputs into groups `s` of sizes `n s`, with
`a_s` true inputs in group `s`. The cells `Y_ij = [#{s : a_s ≥ j} ≥ i]` form a downward-closed
diagram whose area is `Σ_s a_s`, the number of true inputs.

* `cell Outer Inner i j` is the formula for `Y_ij`: the outer rank `i` on the groups, with
  operand `s` replaced by the rank-`j` formula `Inner s j` on group `s`. It computes
  `[i ≤ colHeight x j]` (`eval_cell`), where `colHeight x j = #{s : a_s ≥ j}`.
* A *cell tree* is a formula over the cells, `Formula (ℕ × ℕ)`; `diagram Outer Inner tree`
  replaces each cell by its formula (`eval_diagram`).
* `diagramCheck m J k tree` evaluates the cell tree on every nonincreasing list of `J` column
  heights at most `m`, and compares with `[k ≤ area]`. If it passes, the diagram formula computes
  the rank `k` on every input (`eval_diagram_of_check`): the column heights of any input form
  such a list, and their sum is the number of true inputs.

The leaf count of a diagram formula is the cost of its cell tree when cell `(i, j)` costs the
leaves of its formula (`leaves_diagram`, `leaves_cell`).
-/

namespace ExplicitMajority

open Formula

variable {m : ℕ} {n : Fin m → ℕ}

/-- The formula for cell `(i, j)`: the outer rank `i` over the groups, with operand `s` replaced by
the rank-`j` formula on group `s`. -/
def cell (Outer : ℕ → Formula (Fin m)) (Inner : (s : Fin m) → ℕ → Formula (Fin (n s)))
    (i j : ℕ) : Formula (Σ s, Fin (n s)) :=
  (Outer i).subst fun s => (Inner s j).rename (Sigma.mk s)

/-- The height of column `j` of the diagram of `x`: the number of groups with at least `j` true
inputs. -/
def colHeight (x : (Σ s, Fin (n s)) → Bool) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun s => j ≤ wt fun b => x ⟨s, b⟩).card

theorem eval_cell {Outer : ℕ → Formula (Fin m)} {Inner : (s : Fin m) → ℕ → Formula (Fin (n s))}
    (hO : IsRankFam Outer) (hI : ∀ s, IsRankFam (Inner s)) (i j : ℕ)
    (x : (Σ s, Fin (n s)) → Bool) :
    (cell Outer Inner i j).eval x = decide (i ≤ colHeight x j) := by
  rw [cell, eval_subst]
  simp only [eval_rename]
  have h : (fun s => (Inner s j).eval fun b => x ⟨s, b⟩) =
      fun s => decide (j ≤ wt fun b => x ⟨s, b⟩) := funext fun s => hI s j _
  rw [h, hO, wt_decide]
  rfl

/-- The formula of a cell tree: every cell replaced by its formula. -/
def diagram (Outer : ℕ → Formula (Fin m)) (Inner : (s : Fin m) → ℕ → Formula (Fin (n s)))
    (tree : Formula (ℕ × ℕ)) : Formula (Σ s, Fin (n s)) :=
  tree.subst fun c => cell Outer Inner c.1 c.2

theorem eval_diagram {Outer : ℕ → Formula (Fin m)}
    {Inner : (s : Fin m) → ℕ → Formula (Fin (n s))} (hO : IsRankFam Outer)
    (hI : ∀ s, IsRankFam (Inner s)) (tree : Formula (ℕ × ℕ)) (x : (Σ s, Fin (n s)) → Bool) :
    (diagram Outer Inner tree).eval x = tree.eval fun c => decide (c.1 ≤ colHeight x c.2) := by
  rw [diagram, eval_subst]
  congr 1
  funext c
  exact eval_cell hO hI c.1 c.2 x

theorem leaves_cell (Outer : ℕ → Formula (Fin m)) (Inner : (s : Fin m) → ℕ → Formula (Fin (n s)))
    (i j : ℕ) : (cell Outer Inner i j).leaves = (Outer i).charge fun s => (Inner s j).leaves := by
  rw [cell, leaves_subst]
  simp only [leaves_rename]

theorem leaves_diagram (Outer : ℕ → Formula (Fin m))
    (Inner : (s : Fin m) → ℕ → Formula (Fin (n s))) (tree : Formula (ℕ × ℕ)) :
    (diagram Outer Inner tree).leaves = tree.charge fun c => (cell Outer Inner c.1 c.2).leaves := by
  rw [diagram, leaves_subst]

/-! ### The finite check -/

/-- All nonincreasing lists of length `J` with entries at most `b`. -/
def nonincLists : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | b, J + 1 => (List.range (b + 1)).flatMap fun h => (nonincLists h J).map (h :: ·)

/-- `hs` is nonincreasing and its entries are at most `b`. -/
def Noninc : ℕ → List ℕ → Prop
  | _, [] => True
  | b, h :: hs => h ≤ b ∧ Noninc h hs

theorem mem_nonincLists : ∀ (J b : ℕ) (hs : List ℕ),
    hs ∈ nonincLists b J ↔ hs.length = J ∧ Noninc b hs
  | 0, b, hs => by cases hs <;> simp [nonincLists, Noninc]
  | J + 1, b, hs => by
    cases hs with
    | nil => simp [nonincLists]
    | cons h hs =>
      simp only [nonincLists, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Noninc, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨h', hh', l, hl, rfl, rfl⟩
        rw [mem_nonincLists J] at hl
        exact ⟨hl.1, by omega, hl.2⟩
      · rintro ⟨hlen, hb, hn⟩
        exact ⟨h, by omega, hs, (mem_nonincLists J h hs).mpr ⟨hlen, hn⟩, rfl, rfl⟩

/-- The value of cell `(i, j)` on the diagram with `m` rows available and column heights `hs`
(column `j` is entry `j - 1`; column `0` has all `m` rows). -/
def cellVal (m : ℕ) (hs : List ℕ) (c : ℕ × ℕ) : Bool :=
  if c.2 = 0 then decide (c.1 ≤ m) else decide (c.1 ≤ hs.getD (c.2 - 1) 0)

/-- **The check of a cell tree.** On every diagram with at most `m` rows and `J` columns, the cell
tree tests whether the area is at least `k`. -/
def diagramCheck (m J k : ℕ) (tree : Formula (ℕ × ℕ)) : Bool :=
  (nonincLists m J).all fun hs => tree.eval (cellVal m hs) == decide (k ≤ hs.sum)

theorem noninc_map_range' (H : ℕ → ℕ) (hH : ∀ j, H (j + 1) ≤ H j) :
    ∀ (len p b : ℕ), H p ≤ b → Noninc b ((List.range' p len).map H)
  | 0, _, _, _ => trivial
  | len + 1, p, b, hp => by
    rw [List.range'_succ, List.map_cons]
    exact ⟨hp, noninc_map_range' H hH len (p + 1) (H p) (hH p)⟩

theorem colHeight_eq_sum (x : (Σ s, Fin (n s)) → Bool) (j : ℕ) :
    colHeight x j = ∑ s, if j ≤ wt (fun b => x ⟨s, b⟩) then 1 else 0 := by
  rw [colHeight, Finset.card_filter]

/-- The column heights `1, …, J` add up to `Σ_s min(a_s, J)`. -/
theorem sum_colHeight (x : (Σ s, Fin (n s)) → Bool) :
    ∀ J, ((List.range' 1 J).map (colHeight x)).sum = ∑ s, min (wt fun b => x ⟨s, b⟩) J
  | 0 => by simp
  | J + 1 => by
    rw [List.range'_concat, List.map_append, List.sum_append, sum_colHeight x J]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [colHeight_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> omega

/-- **The diagram constructor is sound.** If the outer and inner families compute every rank,
every group has at most `J` inputs and the cell tree passes the check for rank `k`, the diagram
formula computes the rank `k` on every input. -/
theorem eval_diagram_of_check {Outer : ℕ → Formula (Fin m)}
    {Inner : (s : Fin m) → ℕ → Formula (Fin (n s))} (hO : IsRankFam Outer)
    (hI : ∀ s, IsRankFam (Inner s)) {J k : ℕ} {tree : Formula (ℕ × ℕ)} (hJ : ∀ s, n s ≤ J)
    (hc : diagramCheck m J k tree = true) (x : (Σ s, Fin (n s)) → Bool) :
    (diagram Outer Inner tree).eval x = decide (k ≤ wt x) := by
  set hs := (List.range' 1 J).map (colHeight x) with hs_def
  have ha : ∀ s, (wt fun b => x ⟨s, b⟩) ≤ J := fun s =>
    (wt_le_card _).trans (by rw [Fintype.card_fin]; exact hJ s)
  have hanti : ∀ j, colHeight x (j + 1) ≤ colHeight x j := fun j =>
    Finset.card_le_card fun s hs' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
      omega
  have h1 : colHeight x 1 ≤ m :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hmem : hs ∈ nonincLists m J :=
    (mem_nonincLists J m hs).mpr ⟨by simp [hs], noninc_map_range' _ hanti J 1 m h1⟩
  have hsum : hs.sum = wt x := by
    rw [hs_def, sum_colHeight, wt_sigma]
    exact Finset.sum_congr rfl fun s _ => min_eq_left (ha s)
  have hval : ∀ c, cellVal m hs c = decide (c.1 ≤ colHeight x c.2) := by
    rintro ⟨i, j⟩
    simp only [cellVal]
    split_ifs with hj
    · subst hj
      congr 1
      rw [colHeight, Finset.filter_true_of_mem fun s _ => Nat.zero_le _, Finset.card_univ,
        Fintype.card_fin]
    · congr 1
      rw [List.getD_eq_getElem?_getD, hs_def, List.getElem?_map]
      by_cases hjJ : j - 1 < J
      · rw [List.getElem?_range' hjJ, Option.map_some, Option.getD_some,
          show 1 + 1 * (j - 1) = j by omega]
      · have h0 : colHeight x j = 0 := by
          rw [colHeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _
          have := ha s
          omega
        rw [List.getElem?_eq_none (by rw [List.length_range']; omega), Option.map_none,
          Option.getD_none, h0]
  have hcheck := List.all_eq_true.mp hc hs hmem
  rw [beq_iff_eq] at hcheck
  rw [eval_diagram hO hI, ← hsum, ← hcheck]
  congr 1
  funext c
  exact (hval c).symm

end ExplicitMajority
