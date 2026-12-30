import ExplicitMajority.Digits.Diagram
import ExplicitMajority.Digits.CellTrees
import ExplicitMajority.Ranks.Relabel
import Mathlib.Tactic.IntervalCases

/-!
# The finite rank formulas

Manuscript, §8.3 "Small rank formulas". For each of the ten input sizes
`n ∈ {1, 2, 3, 4, 5, 6, 8, 16, 32, 64}` reached by the construction (the halving from 64 and the
groups of the diagrams), `rank1`, `rank2`, `rank3`, `rank4`, `rank5`, `rank6`, `rank8`, `rank16`,
`rank32` and `rank64` give a formula on `Fin n` for every rank, with the choices of
`verify_two_stop_ranks.py`. The manuscript's table lists the sizes 8, 16, 32 and 64; other sizes
are not needed and not formalized. The choices:

* by default the balanced two-group split of `n` into `⌊n/2⌋` and `⌈n/2⌉` inputs (`splitFin`),
  and duality for the ranks above the middle (`symFam`);
* at rank three: the 14-leaf formula `third5` on five inputs, and Friedman's ternary-label
  formula with the permutations of `(0, 1, 2)` on six inputs, the four linear forms on `𝔽₃²`
  on eight inputs (`rank3of8`) and Kurz's sixteen seven-digit words on sixteen inputs;
* diagram formulas (`diagramOn`, cell trees from `CellTrees.lean`): four groups of four at ranks
  5 and 7 of 16 inputs; four groups of eight at ranks 3, 4 and 6–13 of 32 inputs; the groups
  `(6, 5, 5, 6, 5, 5)` at rank 5 of 32 inputs; eight groups of eight at ranks 3–5 of 64 inputs.

For the groups `(6, 5, 5, 6, 5, 5)` the outer formula is the plain split on six operands
(`rank6Split`), which splits them as `(6 | 5, 5) | (6 | 5, 5)`; with the operand costs of the two
group sizes, its cells cost what the script's weighted splits cost.

Each family computes every rank (`isRankFam_rank32`, `isRankFam_rank64`, …), and the leaf counts
are the manuscript's table `S_n'(k')` (`leaves_rank16`, `leaves_rank32`, `leaves_rank64`).
-/

namespace ExplicitMajority

open Formula

/-! ### Up to eight inputs -/

/-- Every rank of two inputs. -/
def rank2 : ℕ → Formula (Fin 2) := symFam 2 (splitFin rank1 rank1)
/-- Every rank of three inputs. -/
def rank3 : ℕ → Formula (Fin 3) := symFam 3 (splitFin rank1 rank2)
/-- Every rank of four inputs. -/
def rank4 : ℕ → Formula (Fin 4) := symFam 4 (splitFin rank2 rank2)

/-- The 14-leaf third rank of five inputs (manuscript §8.3): with `a = x₀ ∧ x₁`, `A = x₀ ∨ x₁`,
`b = x₂ ∧ x₃`, `B = x₂ ∨ x₃` and `z = x₄`, the formula
`((a ∨ (A ∧ (z ∨ b))) ∧ B) ∨ ((a ∨ b) ∧ z)`. -/
def third5 : Formula (Fin 5) :=
  .or (.and (.or (.and (.var 0) (.var 1))
        (.and (.or (.var 0) (.var 1)) (.or (.var 4) (.and (.var 2) (.var 3)))))
      (.or (.var 2) (.var 3)))
    (.and (.or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))) (.var 4))

/-- The ranks of five inputs up to the middle. -/
def rank5Base (k : ℕ) : Formula (Fin 5) := if k = 3 then third5 else splitFin rank2 rank3 k
/-- Every rank of five inputs. -/
def rank5 : ℕ → Formula (Fin 5) := symFam 5 rank5Base

/-- Six ternary labels: the permutations of `(0, 1, 2)`. -/
def sixLabels : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- The ranks of six inputs up to the middle. -/
def rank6Base (k : ℕ) : Formula (Fin 6) :=
  if k = 3 then ternaryThirdRank sixLabels else splitFin rank3 rank3 k
/-- Every rank of six inputs. -/
def rank6 : ℕ → Formula (Fin 6) := symFam 6 rank6Base
/-- The plain split on six inputs, without the ternary third rank: the outer formula of the
groups `(6, 5, 5, 6, 5, 5)`. -/
def rank6Split : ℕ → Formula (Fin 6) := symFam 6 (splitFin rank3 rank3)

/-- The ranks of eight inputs up to the middle. -/
def rank8Base (k : ℕ) : Formula (Fin 8) := if k = 3 then rank3of8 else splitFin rank4 rank4 k
/-- Every rank of eight inputs. -/
def rank8 : ℕ → Formula (Fin 8) := symFam 8 rank8Base

/-- The family used on a group of `n` inputs inside a diagram. The diagrams here only have groups
of 4, 5, 6 or 8 inputs; the fallback `atLeast n` for other sizes is correct but never used and
not optimized. -/
def famOf : (n : ℕ) → ℕ → Formula (Fin n)
  | 4 => rank4
  | 5 => rank5
  | 6 => rank6
  | 8 => rank8
  | n => atLeast n

theorem isRankFam_rank2 : IsRankFam rank2 :=
  isRankFam_symFam (isRankFam_splitFin isRankFam_rank1 isRankFam_rank1) (Fintype.card_fin _)

theorem isRankFam_rank3 : IsRankFam rank3 :=
  isRankFam_symFam (isRankFam_splitFin isRankFam_rank1 isRankFam_rank2) (Fintype.card_fin _)

theorem isRankFam_rank4 : IsRankFam rank4 :=
  isRankFam_symFam (isRankFam_splitFin isRankFam_rank2 isRankFam_rank2) (Fintype.card_fin _)

theorem eval_third5 (x : Fin 5 → Bool) : third5.eval x = decide (3 ≤ wt x) := by
  revert x
  decide

theorem isRankFam_rank5 : IsRankFam rank5 :=
  isRankFam_symFam (isRankFam_ite (isRankFam_splitFin isRankFam_rank2 isRankFam_rank3) (· = 3)
    (f := fun _ => third5) fun k hk x => by subst hk; exact eval_third5 x) (Fintype.card_fin _)

theorem trifferent_sixLabels : Trifferent sixLabels := by
  unfold Trifferent
  decide

theorem isRankFam_rank6 : IsRankFam rank6 :=
  isRankFam_symFam (isRankFam_ite (isRankFam_splitFin isRankFam_rank3 isRankFam_rank3) (· = 3)
    (f := fun _ => ternaryThirdRank sixLabels)
    fun k hk x => by subst hk; exact eval_ternaryThirdRank sixLabels trifferent_sixLabels x)
    (Fintype.card_fin _)

theorem isRankFam_rank6Split : IsRankFam rank6Split :=
  isRankFam_symFam (isRankFam_splitFin isRankFam_rank3 isRankFam_rank3) (Fintype.card_fin _)

theorem isRankFam_rank8 : IsRankFam rank8 :=
  isRankFam_symFam (isRankFam_ite (isRankFam_splitFin isRankFam_rank4 isRankFam_rank4) (· = 3)
    (f := fun _ => rank3of8) fun k hk x => by subst hk; exact rank3of8_correct x)
    (Fintype.card_fin _)

theorem isRankFam_famOf (n : ℕ) : IsRankFam (famOf n) := by
  intro k x
  unfold famOf
  split
  · exact isRankFam_rank4 k x
  · exact isRankFam_rank5 k x
  · exact isRankFam_rank6 k x
  · exact isRankFam_rank8 k x
  · exact eval_atLeast _ k x

/-! ### Diagram formulas on `Fin N` -/

/-- The variables of the groups, laid out consecutively in `Fin N`. -/
def groupEmb {m : ℕ} (n : Fin m → ℕ) (N : ℕ) (h : ∑ s, n s = N) : (Σ s, Fin (n s)) ≃ Fin N :=
  finSigmaFinEquiv.trans (finCongr h)

/-- The diagram formula of a cell tree on groups of sizes `n s`, with outer family `Outer`, inner
families `famOf (n s)`, and variables renamed into `Fin N`. -/
def diagramOn {m : ℕ} (N : ℕ) (n : Fin m → ℕ) (h : ∑ s, n s = N) (Outer : ℕ → Formula (Fin m))
    (tree : Formula (ℕ × ℕ)) : Formula (Fin N) :=
  (diagram Outer (fun s => famOf (n s)) tree).rename (groupEmb n N h)

theorem eval_diagramOn {m N : ℕ} {n : Fin m → ℕ} {h : ∑ s, n s = N}
    {Outer : ℕ → Formula (Fin m)} (hO : IsRankFam Outer) {J k : ℕ} {tree : Formula (ℕ × ℕ)}
    (hJ : ∀ s, n s ≤ J) (hc : diagramCheck m J k tree = true) (x : Fin N → Bool) :
    (diagramOn N n h Outer tree).eval x = decide (k ≤ wt x) := by
  rw [diagramOn, eval_rename,
    eval_diagram_of_check hO (fun s => isRankFam_famOf (n s)) hJ hc]
  exact congrArg (fun w => decide (k ≤ w)) (wt_comp_equiv (groupEmb n N h) x)

theorem leaves_diagramOn {m : ℕ} (N : ℕ) (n : Fin m → ℕ) (h : ∑ s, n s = N)
    (Outer : ℕ → Formula (Fin m)) (tree : Formula (ℕ × ℕ)) :
    (diagramOn N n h Outer tree).leaves =
      tree.charge fun c => (Outer c.1).charge fun s => (famOf (n s) c.2).leaves := by
  rw [diagramOn, leaves_rename, leaves_diagram]
  simp only [leaves_cell]

/-- With groups of equal size `d`, a cell costs the product of the outer and inner leaf counts. -/
theorem leaves_diagramOn_const {m d N : ℕ} (h : ∑ _s : Fin m, d = N)
    (Outer : ℕ → Formula (Fin m)) (tree : Formula (ℕ × ℕ)) :
    (diagramOn N (fun _ => d) h Outer tree).leaves =
      tree.charge fun c => (Outer c.1).leaves * (famOf d c.2).leaves := by
  rw [leaves_diagramOn]
  congr 1
  funext c
  rw [Formula.charge_const_weight, Nat.mul_comm]

/-! ### Sixteen, thirty-two and sixty-four inputs -/

/-- Kurz's trifferent code: sixteen ternary words of length seven, as base-ten integers. -/
def kurzWords : List ℕ :=
  [0, 13, 110, 277, 426, 458, 797, 885, 929, 1258, 1342, 1455, 1804, 1841, 1934, 2004]

/-- Label `i` is the word `kurzWords[i]`, coordinate `c` being its ternary digit of weight
`3^(6 - c)`. -/
def kurzLabels (i : Fin 16) (c : Fin 7) : Fin 3 :=
  ⟨kurzWords.getD i 0 / 3 ^ (6 - c.val) % 3, Nat.mod_lt _ (by norm_num)⟩

theorem trifferent_kurzLabels : Trifferent kurzLabels := by
  unfold Trifferent
  decide +kernel

/-- A diagram on four groups of four. -/
def diag44 (tree : Formula (ℕ × ℕ)) : Formula (Fin 16) :=
  diagramOn 16 (fun _ : Fin 4 => 4) (by decide) rank4 tree

/-- A diagram on four groups of eight. -/
def diag84 (tree : Formula (ℕ × ℕ)) : Formula (Fin 32) :=
  diagramOn 32 (fun _ : Fin 4 => 8) (by decide) rank4 tree

/-- The group sizes `(6, 5, 5, 6, 5, 5)`. -/
def profile6555 : Fin 6 → ℕ := ![6, 5, 5, 6, 5, 5]

/-- A diagram on the groups `(6, 5, 5, 6, 5, 5)`. -/
def diag6555 (tree : Formula (ℕ × ℕ)) : Formula (Fin 32) :=
  diagramOn 32 profile6555 (by decide) rank6Split tree

/-- A diagram on eight groups of eight. -/
def diag88 (tree : Formula (ℕ × ℕ)) : Formula (Fin 64) :=
  diagramOn 64 (fun _ : Fin 8 => 8) (by decide) rank8 tree

/-- The ranks of sixteen inputs up to the middle. -/
def rank16Base : ℕ → Formula (Fin 16)
  | 3 => ternaryThirdRank kurzLabels
  | 5 => diag44 CellTrees.t44_5
  | 7 => diag44 CellTrees.t44_7
  | k => splitFin rank8 rank8 k

/-- Every rank of sixteen inputs. -/
def rank16 : ℕ → Formula (Fin 16) := symFam 16 rank16Base

/-- The ranks of thirty-two inputs up to the middle. -/
def rank32Base : ℕ → Formula (Fin 32)
  | 3 => diag84 CellTrees.t84_3
  | 4 => diag84 CellTrees.t84_4
  | 5 => diag6555 CellTrees.t6555_5
  | 6 => diag84 CellTrees.t84_6
  | 7 => diag84 CellTrees.t84_7
  | 8 => diag84 CellTrees.t84_8
  | 9 => diag84 CellTrees.t84_9
  | 10 => diag84 CellTrees.t84_10
  | 11 => diag84 CellTrees.t84_11
  | 12 => diag84 CellTrees.t84_12
  | 13 => diag84 CellTrees.t84_13
  | k => splitFin rank16 rank16 k

/-- Every rank of thirty-two inputs. -/
def rank32 : ℕ → Formula (Fin 32) := symFam 32 rank32Base

/-- The ranks of sixty-four inputs up to the middle. -/
def rank64Base : ℕ → Formula (Fin 64)
  | 3 => diag88 CellTrees.t88_3
  | 4 => diag88 CellTrees.t88_4
  | 5 => diag88 CellTrees.t88_5
  | k => splitFin rank32 rank32 k

/-- Every rank of sixty-four inputs. -/
def rank64 : ℕ → Formula (Fin 64) := symFam 64 rank64Base

/-! ### The checks of the cell trees -/

theorem check_t44_5 : diagramCheck 4 4 5 CellTrees.t44_5 = true := by decide +kernel
theorem check_t44_7 : diagramCheck 4 4 7 CellTrees.t44_7 = true := by decide +kernel
theorem check_t84_3 : diagramCheck 4 8 3 CellTrees.t84_3 = true := by decide +kernel
theorem check_t84_4 : diagramCheck 4 8 4 CellTrees.t84_4 = true := by decide +kernel
theorem check_t84_6 : diagramCheck 4 8 6 CellTrees.t84_6 = true := by decide +kernel
theorem check_t84_7 : diagramCheck 4 8 7 CellTrees.t84_7 = true := by decide +kernel
theorem check_t84_8 : diagramCheck 4 8 8 CellTrees.t84_8 = true := by decide +kernel
theorem check_t84_9 : diagramCheck 4 8 9 CellTrees.t84_9 = true := by decide +kernel
theorem check_t84_10 : diagramCheck 4 8 10 CellTrees.t84_10 = true := by decide +kernel
theorem check_t84_11 : diagramCheck 4 8 11 CellTrees.t84_11 = true := by decide +kernel
theorem check_t84_12 : diagramCheck 4 8 12 CellTrees.t84_12 = true := by decide +kernel
theorem check_t84_13 : diagramCheck 4 8 13 CellTrees.t84_13 = true := by decide +kernel
theorem check_t6555_5 : diagramCheck 6 6 5 CellTrees.t6555_5 = true := by decide +kernel
theorem check_t88_3 : diagramCheck 8 8 3 CellTrees.t88_3 = true := by decide +kernel
theorem check_t88_4 : diagramCheck 8 8 4 CellTrees.t88_4 = true := by decide +kernel
theorem check_t88_5 : diagramCheck 8 8 5 CellTrees.t88_5 = true := by decide +kernel

/-! ### Correctness -/

theorem isRankFam_rank16Base : IsRankFam rank16Base := by
  intro k x
  unfold rank16Base
  split
  · exact eval_ternaryThirdRank kurzLabels trifferent_kurzLabels x
  · exact eval_diagramOn isRankFam_rank4 (fun _ => le_rfl) check_t44_5 x
  · exact eval_diagramOn isRankFam_rank4 (fun _ => le_rfl) check_t44_7 x
  · exact isRankFam_splitFin isRankFam_rank8 isRankFam_rank8 _ x

theorem isRankFam_rank16 : IsRankFam rank16 :=
  isRankFam_symFam isRankFam_rank16Base (Fintype.card_fin _)

theorem isRankFam_rank32Base : IsRankFam rank32Base := by
  intro k x
  have h8 : ∀ s : Fin 4, (fun _ : Fin 4 => 8) s ≤ 8 := fun _ => le_rfl
  unfold rank32Base
  split
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_3 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_4 x
  · exact eval_diagramOn isRankFam_rank6Split (fun s => by fin_cases s <;> decide)
      check_t6555_5 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_6 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_7 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_8 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_9 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_10 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_11 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_12 x
  · exact eval_diagramOn isRankFam_rank4 h8 check_t84_13 x
  · exact isRankFam_splitFin isRankFam_rank16 isRankFam_rank16 _ x

/-- **Every rank of thirty-two inputs.** -/
theorem isRankFam_rank32 : IsRankFam rank32 :=
  isRankFam_symFam isRankFam_rank32Base (Fintype.card_fin _)

theorem isRankFam_rank64Base : IsRankFam rank64Base := by
  intro k x
  have h8 : ∀ s : Fin 8, (fun _ : Fin 8 => 8) s ≤ 8 := fun _ => le_rfl
  unfold rank64Base
  split
  · exact eval_diagramOn isRankFam_rank8 h8 check_t88_3 x
  · exact eval_diagramOn isRankFam_rank8 h8 check_t88_4 x
  · exact eval_diagramOn isRankFam_rank8 h8 check_t88_5 x
  · exact isRankFam_splitFin isRankFam_rank32 isRankFam_rank32 _ x

/-- **Every rank of sixty-four inputs.** -/
theorem isRankFam_rank64 : IsRankFam rank64 :=
  isRankFam_symFam isRankFam_rank64Base (Fintype.card_fin _)

/-! ### Leaf counts: the manuscript's table `S_n'(k')` -/

/-- `S_2`. -/
def table2 : List ℕ := [0, 2, 2]
/-- `S_3`. -/
def table3 : List ℕ := [0, 3, 5, 3]
/-- `S_4`. -/
def table4 : List ℕ := [0, 4, 8, 8, 4]
/-- `S_5`. -/
def table5 : List ℕ := [0, 5, 12, 14, 12, 5]
/-- `S_6`. -/
def table6 : List ℕ := [0, 6, 16, 18, 18, 16, 6]
/-- `S_8`, as in the manuscript's table. -/
def table8 : List ℕ := [0, 8, 24, 32, 48, 48, 32, 24, 8]
/-- `S_16`, as in the manuscript's table, extended by duality. -/
def table16 : List ℕ :=
  [0, 16, 64, 112, 224, 288, 384, 416, 448, 448, 416, 384, 288, 224, 112, 64, 16]
/-- `S_32`, as in the manuscript's table and the eight costs after it, extended by duality. -/
def table32 : List ℕ :=
  [0, 32, 160, 352, 768, 1124, 1856, 2336, 3360, 4128, 4928, 5568, 6464, 6880, 7648, 7776, 7808,
    7808, 7776, 7648, 6880, 6464, 5568, 4928, 4128, 3360, 2336, 1856, 1124, 768, 352, 160, 32]
/-- `S_64(k')` for `k' ≤ 5`, as in the manuscript's table. -/
def table64 : List ℕ := [0, 64, 384, 896, 2240, 3520]

theorem leaves_rank2 (k : ℕ) : (rank2 k).leaves = table2.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) (by
    intro k hk
    rw [leaves_splitFin]
    simp only [leaves_rank1]
    revert k
    decide) k

theorem leaves_rank3 (k : ℕ) : (rank3 k).leaves = table3.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) (by
    intro k hk
    rw [leaves_splitFin]
    simp only [leaves_rank1, leaves_rank2]
    revert k
    decide) k

theorem leaves_rank4 (k : ℕ) : (rank4 k).leaves = table4.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) (by
    intro k hk
    rw [leaves_splitFin]
    simp only [leaves_rank2]
    revert k
    decide) k

theorem leaves_rank5 (k : ℕ) : (rank5 k).leaves = table5.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) (by
    intro k hk
    unfold rank5Base
    split_ifs with h
    · subst h
      rfl
    · rw [leaves_splitFin]
      simp only [leaves_rank2, leaves_rank3]
      revert k
      decide) k

theorem leaves_rank6 (k : ℕ) : (rank6 k).leaves = table6.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) (by
    intro k hk
    unfold rank6Base
    split_ifs with h
    · subst h
      rw [leaves_ternaryThirdRank]
      rfl
    · rw [leaves_splitFin]
      simp only [leaves_rank3]
      revert k
      decide) k

theorem leaves_rank8 (k : ℕ) : (rank8 k).leaves = table8.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) (by
    intro k hk
    unfold rank8Base
    split_ifs with h
    · subst h
      rw [rank3of8_leaves]
      rfl
    · rw [leaves_splitFin]
      simp only [leaves_rank4]
      revert k
      decide) k

theorem rank16Base_eq_split {k : ℕ} (h3 : k ≠ 3) (h5 : k ≠ 5) (h7 : k ≠ 7) :
    rank16Base k = splitFin rank8 rank8 k := by
  unfold rank16Base
  split <;> simp_all

theorem leaves_rank16Base : ∀ k ≤ 8, (rank16Base k).leaves = table16.getD k 0 := by
  intro k hk
  by_cases h3 : k = 3
  · subst h3
    rw [show rank16Base 3 = ternaryThirdRank kurzLabels from rfl, leaves_ternaryThirdRank]
    rfl
  by_cases h5 : k = 5
  · subst h5
    rw [show rank16Base 5 = diag44 CellTrees.t44_5 from rfl, diag44, leaves_diagramOn_const]
    simp only [show famOf 4 = rank4 from rfl, leaves_rank4]
    decide
  by_cases h7 : k = 7
  · subst h7
    rw [show rank16Base 7 = diag44 CellTrees.t44_7 from rfl, diag44, leaves_diagramOn_const]
    simp only [show famOf 4 = rank4 from rfl, leaves_rank4]
    decide
  rw [rank16Base_eq_split h3 h5 h7, leaves_splitFin]
  simp only [leaves_rank8]
  revert k
  decide

/-- **The leaf counts `S_16`** of the manuscript's table, for every rank. -/
theorem leaves_rank16 (k : ℕ) : (rank16 k).leaves = table16.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) leaves_rank16Base k

/-- The cost of a diagram on four groups of eight: cell `(i, j)` costs `S_4(i) S_8(j)`. -/
theorem leaves_diag84 (tree : Formula (ℕ × ℕ)) :
    (diag84 tree).leaves = tree.charge fun c => table4.getD c.1 0 * table8.getD c.2 0 := by
  rw [diag84, leaves_diagramOn_const]
  simp only [leaves_rank4, show famOf 8 = rank8 from rfl, leaves_rank8]

/-- The cost of a diagram on eight groups of eight: cell `(i, j)` costs `S_8(i) S_8(j)`. -/
theorem leaves_diag88 (tree : Formula (ℕ × ℕ)) :
    (diag88 tree).leaves = tree.charge fun c => table8.getD c.1 0 * table8.getD c.2 0 := by
  rw [diag88, leaves_diagramOn_const]
  simp only [show famOf 8 = rank8 from rfl, leaves_rank8]

theorem leaves_famOf_profile6555 (s : Fin 6) (j : ℕ) :
    (famOf (profile6555 s) j).leaves = (if s.val % 3 = 0 then table6 else table5).getD j 0 := by
  fin_cases s
  · exact leaves_rank6 j
  · exact leaves_rank5 j
  · exact leaves_rank5 j
  · exact leaves_rank6 j
  · exact leaves_rank5 j
  · exact leaves_rank5 j

/-- The cost of a diagram on the groups `(6, 5, 5, 6, 5, 5)`: cell `(i, j)` costs the outer split
`rank6Split i` with operand `s` charged `S_6(j)` or `S_5(j)`. -/
theorem leaves_diag6555 (tree : Formula (ℕ × ℕ)) :
    (diag6555 tree).leaves = tree.charge fun c => (rank6Split c.1).charge fun s =>
      (if s.val % 3 = 0 then table6 else table5).getD c.2 0 := by
  rw [diag6555, leaves_diagramOn]
  simp only [leaves_famOf_profile6555]

theorem rank32Base_eq_split {k : ℕ} (h : k < 3 ∨ 13 < k) :
    rank32Base k = splitFin rank16 rank16 k := by
  unfold rank32Base
  split <;> first | rfl | omega

theorem leaves_rank32Base : ∀ k ≤ 16, (rank32Base k).leaves = table32.getD k 0 := by
  intro k hk
  by_cases h : k < 3 ∨ 13 < k
  · rw [rank32Base_eq_split h, leaves_splitFin]
    simp only [leaves_rank16]
    revert k
    decide
  · have h3 : 3 ≤ k := by omega
    have h13 : k ≤ 13 := by omega
    interval_cases k
    · rw [show rank32Base 3 = diag84 CellTrees.t84_3 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 4 = diag84 CellTrees.t84_4 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 5 = diag6555 CellTrees.t6555_5 from rfl, leaves_diag6555]
      decide +kernel
    · rw [show rank32Base 6 = diag84 CellTrees.t84_6 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 7 = diag84 CellTrees.t84_7 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 8 = diag84 CellTrees.t84_8 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 9 = diag84 CellTrees.t84_9 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 10 = diag84 CellTrees.t84_10 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 11 = diag84 CellTrees.t84_11 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 12 = diag84 CellTrees.t84_12 from rfl, leaves_diag84]; decide
    · rw [show rank32Base 13 = diag84 CellTrees.t84_13 from rfl, leaves_diag84]; decide

/-- **The leaf counts `S_32`** of the manuscript's table (and the eight costs after it), for
every rank. -/
theorem leaves_rank32 (k : ℕ) : (rank32 k).leaves = table32.getD k 0 :=
  leaves_symFam_eq (by decide) (by decide) leaves_rank32Base k

theorem leaves_rank64Base : ∀ k ≤ 5, (rank64Base k).leaves = table64.getD k 0 := by
  intro k hk
  by_cases h : k < 3
  · have : rank64Base k = splitFin rank32 rank32 k := by
      unfold rank64Base
      split <;> first | rfl | omega
    rw [this, leaves_splitFin]
    simp only [leaves_rank32]
    revert k
    decide
  · have h3 : 3 ≤ k := by omega
    interval_cases k
    · rw [show rank64Base 3 = diag88 CellTrees.t88_3 from rfl, leaves_diag88]; decide
    · rw [show rank64Base 4 = diag88 CellTrees.t88_4 from rfl, leaves_diag88]; decide
    · rw [show rank64Base 5 = diag88 CellTrees.t88_5 from rfl, leaves_diag88]; decide

/-- **The leaf counts `S_64(k')`, `k' ≤ 5`,** of the manuscript's table. -/
theorem leaves_rank64 (k : ℕ) (hk : k ≤ 5) : (rank64 k).leaves = table64.getD k 0 := by
  rw [rank64, leaves_symFam]
  split_ifs
  · exact leaves_rank64Base k hk
  · omega

/-- The top ranks of sixty-four inputs cost as much as the complementary bottom ranks. -/
theorem leaves_rank64_top {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 32) :
    (rank64 (65 - k)).leaves = (rank64 k).leaves := by
  rw [rank64, leaves_symFam, leaves_symFam]
  split_ifs <;> first | omega | (congr 2; omega)

end ExplicitMajority
