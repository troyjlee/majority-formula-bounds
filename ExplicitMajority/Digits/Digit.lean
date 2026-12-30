import ExplicitMajority.Digits.SmallRanks

/-!
# The finite digit operations

Manuscript, §8.2 (equation (digit)) and §8.4 "The finite operations".

A **digit operation** (`DigitOp`) on `q` inputs has `q` monotone outputs `f_j` with weights
`d_j ≥ 1`; on every input `x` (the marks being its true bits) it conserves the number of marks
and satisfies `Σ_j d_j f_j(x) ≤ |x|²`. On the high side the marks are the zeros and the dual outputs are used
(`DigitOp.dual_conserve`, `DigitOp.dual_square`).

* `digit2` and `digit4` are exact sorts with weights `2j - 1`; their outputs cost `(2, 2)` and
  `(4, 8, 8, 4)` leaves, i.e. `(m_j) = (1, 1)` and `(1, 2, 2, 1)`.
* `digit64` has two halves of 32 inputs, `Fin 32 ⊕ Fin 32`, and fifteen bands of outputs
  (`bands64`). A direct band of width `g` starting at rank `k'` outputs, for each residue
  `t < g`, the OR over `k' - 32 ≤ i ≤ 32`, `i ≡ t (mod g)`, of `[a₁ ≥ i] ∧ [a₂ ≥ k' - i]`
  (`residueTest`); a dual band is the dual of this test at rank `66 - k' - g`; a single exact rank
  is `rank64 k'`. The outputs depend only on the two half-counts `a₁, a₂ ∈ {0, …, 32}`
  (`eval_digit64`), every band holds as many marks as in a sorted word (`bandBits_count`), and
  conservation and equation (digit) hold for every Boolean input (`count_digit64`,
  `square_digit64`). The leaf counts of the 64 outputs are the vector `(64 m_j)` computed by
  `verify_two_stop_ranks.py` (`leaves_digit64`); they total 966 032 (`sum_leaves_digit64`).

The finite facts about the half-counts are checked by evaluation in the kernel over all
`33 × 33` pairs.
-/

namespace ExplicitMajority

open Formula

/-! ### Digit operations -/

/-- A **digit operation** (manuscript §8.2, equation (digit)) on the inputs `α`: as many monotone
output formulas `outs` as there are inputs, with weights `ds ≥ 1` (paired by position), such that
for every input `x` the outputs hold as many marks (true bits) as the input, and
`Σ_j d_j f_j(x) ≤ |x|²`. -/
structure DigitOp (α : Type*) [Fintype α] where
  /-- The output formulas. -/
  outs : List (Formula α)
  /-- The weights of the outputs. -/
  ds : List ℕ
  /-- One output per input slot: the `q` outputs replace the `q` inputs. -/
  length_outs : outs.length = Fintype.card α
  length_ds : ds.length = outs.length
  one_le_ds : ∀ d ∈ ds, 1 ≤ d
  /-- Conservation: the outputs hold as many marks as the input. -/
  conserve : ∀ x, (outs.map fun f => f.eval x).count true = wt x
  /-- Equation (digit). -/
  square : ∀ x, (List.zipWith (fun f d => if f.eval x then d else 0) outs ds).sum ≤ wt x ^ 2

namespace DigitOp

variable {α : Type*} [Fintype α]

theorem count_false_map_not (l : List Bool) : (l.map fun b => !b).count false = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

/-- **The high side.** With the marks being the zeros, the dual outputs hold as many zeros as the
input. -/
theorem dual_conserve (D : DigitOp α) (x : α → Bool) :
    ((D.outs.map Formula.dual).map fun f => f.eval x).count false = wt fun a => !x a := by
  rw [← D.conserve (fun a => !x a), List.map_map, ← count_false_map_not, List.map_map]
  congr 2
  funext f
  simp [eval_dual]

/-- **The high side.** Equation (digit) for the dual outputs, the marks being the zeros: an
output contributes its weight when it is zero. -/
theorem dual_square (D : DigitOp α) (x : α → Bool) :
    (List.zipWith (fun f d => if f.eval x then 0 else d) (D.outs.map Formula.dual) D.ds).sum ≤
      (wt fun a => !x a) ^ 2 := by
  refine le_of_eq_of_le ?_ (D.square fun a => !x a)
  rw [List.zipWith_map_left]
  congr 2
  funext f d
  rw [eval_dual]
  cases f.eval fun a => !x a <;> rfl

end DigitOp

theorem count_map_range_lt (n a : ℕ) :
    ((List.range n).map fun i => decide (i < a)).count true = min a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    by_cases h : n < a
    · simp [h]
      omega
    · simp [h]
      omega

theorem sum_map_range_odd (n a : ℕ) :
    ((List.range n).map fun i => if i < a then 2 * i + 1 else 0).sum = min a n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : n < a
    · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [show min a n = n by omega, show min a (n + 1) = n + 1 by omega]
      ring
    · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [show min a n = a by omega, show min a (n + 1) = a by omega]
      simp

/-- The exact sort of `n` inputs with the marks first: output `j` (from `0`) is rank `j + 1`, with
weight `2j + 1`; the first `y` odd numbers add up to `y²`. -/
def sortDigit (n : ℕ) (F : ℕ → Formula (Fin n)) (hF : IsRankFam F) : DigitOp (Fin n) where
  outs := (List.range n).map fun j => F (j + 1)
  ds := (List.range n).map fun j => 2 * j + 1
  length_outs := by simp
  length_ds := by simp
  one_le_ds := by simp
  conserve := fun x => by
    have h := wt_le_card x
    rw [Fintype.card_fin] at h
    rw [List.map_map]
    simp only [Function.comp_def, hF _ x]
    rw [show (fun j => decide (j + 1 ≤ wt x)) = fun j => decide (j < wt x) from
      funext fun j => decide_eq_decide.mpr Nat.succ_le_iff, count_map_range_lt]
    exact min_eq_left h
  square := fun x => by
    have h := wt_le_card x
    rw [Fintype.card_fin] at h
    rw [List.zipWith_map, List.zipWith_self]
    simp only [hF _ x]
    rw [show (fun j => if decide (j + 1 ≤ wt x) = true then 2 * j + 1 else 0) =
      fun j => if j < wt x then 2 * j + 1 else 0 from funext fun j => by
        simp only [decide_eq_true_eq, Nat.succ_le_iff], sum_map_range_odd, min_eq_left h]

/-- The digit operation for `q = 2`: the exact sort of two inputs. -/
def digit2 : DigitOp (Fin 2) := sortDigit 2 rank2 isRankFam_rank2

/-- The digit operation for `q = 4`: the exact sort of four inputs. -/
def digit4 : DigitOp (Fin 4) := sortDigit 4 rank4 isRankFam_rank4

/-- The outputs of `digit2` cost `(2, 2)` leaves: `(m_j) = (1, 1)`. -/
theorem leaves_digit2 : digit2.outs.map Formula.leaves = [2, 2] := by
  simp only [digit2, sortDigit, List.map_map, Function.comp_def, leaves_rank2]
  decide

/-- The outputs of `digit4` cost `(4, 8, 8, 4)` leaves: `(m_j) = (1, 2, 2, 1)`. -/
theorem leaves_digit4 : digit4.outs.map Formula.leaves = [4, 8, 8, 4] := by
  simp only [digit4, sortDigit, List.map_map, Function.comp_def, leaves_rank4]
  decide

theorem ds_digit2 : digit2.ds = [1, 3] := rfl

theorem ds_digit4 : digit4.ds = [1, 3, 5, 7] := rfl

/-! ### The 64-output operation -/

/-- How a band of the 64-output operation computes its outputs. -/
inductive BandRule
  /-- A single exact rank of all 64 inputs. -/
  | exact
  /-- One residue test per residue class. -/
  | direct
  /-- The duals of the residue tests on the zeros. -/
  | dual
  deriving DecidableEq

/-- The fifteen bands of the 64-output operation (manuscript §8.4): first rank, width, weight and
rule. -/
def bands64 : List (ℕ × ℕ × ℕ × BandRule) :=
  [(1, 1, 1, .exact), (2, 1, 3, .exact), (3, 1, 5, .exact), (4, 1, 7, .exact), (5, 1, 9, .exact),
    (6, 2, 11, .dual), (8, 3, 17, .dual), (11, 4, 23, .dual), (15, 7, 33, .dual),
    (22, 12, 51, .dual), (34, 15, 81, .direct), (49, 10, 111, .direct), (59, 4, 121, .direct),
    (63, 1, 127, .exact), (64, 1, 127, .exact)]

/-- The `i` with `r - 32 ≤ i ≤ 32` (for `r < 32`, all `i ≤ 32`) and `i % g = t`. For a residue
`t < g` these are the `i ≡ t (mod g)`; every band uses `t < g`. -/
def residueTerms (r g t : ℕ) : List ℕ :=
  (List.range' (r - 32) (33 - (r - 32))).filter fun i => i % g = t

/-- The residue test of rank `r`, width `g` and residue `t` on the two halves: the OR over
`i ∈ residueTerms r g t` of `[a₁ ≥ i] ∧ [a₂ ≥ r - i]`. -/
def residueTest (r g t : ℕ) : Formula (Fin 32 ⊕ Fin 32) :=
  bigOr ((residueTerms r g t).map fun i =>
    .and ((rank32 i).rename Sum.inl) ((rank32 (r - i)).rename Sum.inr))

/-- The outputs of one band. A dual band of width `g` starting at `k'` uses the residue tests at
rank `66 - k' - g` on the zeros. -/
def bandOuts : ℕ × ℕ × ℕ × BandRule → List (Formula (Fin 32 ⊕ Fin 32))
  | (k, _, _, .exact) => [(rank64 k).rename finSumFinEquiv.symm]
  | (k, g, _, .direct) => (List.range g).map (residueTest k g)
  | (k, g, _, .dual) => (List.range g).map fun t => (residueTest (66 - k - g) g t).dual

/-- The 64 outputs, band by band. -/
def digit64Outs : List (Formula (Fin 32 ⊕ Fin 32)) := bands64.flatMap bandOuts

/-- The weights of the 64 outputs: every output of a band has the band's weight. -/
def digit64Weights : List ℕ := bands64.flatMap fun b => List.replicate b.2.1 b.2.2.1

/-- The residue test as a function of the half-counts. -/
def residueBit (r g t a₁ a₂ : ℕ) : Bool :=
  (residueTerms r g t).any fun i => decide (i ≤ a₁) && decide (r - i ≤ a₂)

/-- The outputs of one band as a function of the half-counts. -/
def bandBits (a₁ a₂ : ℕ) : ℕ × ℕ × ℕ × BandRule → List Bool
  | (k, _, _, .exact) => [decide (k ≤ a₁ + a₂)]
  | (k, g, _, .direct) => (List.range g).map fun t => residueBit k g t a₁ a₂
  | (k, g, _, .dual) => (List.range g).map fun t =>
      !residueBit (66 - k - g) g t (32 - a₁) (32 - a₂)

/-- The 64 outputs as a function of the half-counts `a₁` and `a₂`. -/
def gateBits (a₁ a₂ : ℕ) : List Bool := bands64.flatMap (bandBits a₁ a₂)

/-- `Σ_j d_j b_j`, pairing bits and weights by position. -/
def weightedSum (bs : List Bool) (ds : List ℕ) : ℕ :=
  (List.zipWith (fun b d => if b then d else 0) bs ds).sum

theorem eval_residueTest (r g t : ℕ) (x : Fin 32 ⊕ Fin 32 → Bool) :
    (residueTest r g t).eval x = residueBit r g t (wt (x ∘ Sum.inl)) (wt (x ∘ Sum.inr)) := by
  have h : ∀ k y, (rank32 k).eval y = decide (k ≤ wt y) := isRankFam_rank32
  simp only [residueTest, residueBit, eval_bigOr, List.any_map, Function.comp_def, eval,
    eval_rename, h]

theorem eval_bandOuts (b : ℕ × ℕ × ℕ × BandRule) (x : Fin 32 ⊕ Fin 32 → Bool) :
    (bandOuts b).map (fun f => f.eval x) = bandBits (wt (x ∘ Sum.inl)) (wt (x ∘ Sum.inr)) b := by
  obtain ⟨k, g, d, rule⟩ := b
  cases rule
  · simp only [bandOuts, bandBits, List.map_cons, List.map_nil, eval_rename]
    rw [show (fun i => x (finSumFinEquiv.symm i)) = x ∘ finSumFinEquiv.symm from rfl,
      isRankFam_rank64, wt_comp_equiv, wt_sum]
  · simp only [bandOuts, bandBits, List.map_map, Function.comp_def, eval_residueTest]
  · have h₁ : (wt fun a => !x (Sum.inl a)) = 32 - wt fun a => x (Sum.inl a) := by
      rw [show (fun a => !x (Sum.inl a)) = fun a => !(x ∘ Sum.inl) a from rfl, wt_not,
        Fintype.card_fin]
      rfl
    have h₂ : (wt fun a => !x (Sum.inr a)) = 32 - wt fun a => x (Sum.inr a) := by
      rw [show (fun a => !x (Sum.inr a)) = fun a => !(x ∘ Sum.inr) a from rfl, wt_not,
        Fintype.card_fin]
      rfl
    simp only [bandOuts, bandBits, List.map_map, Function.comp_def, eval_dual, eval_residueTest]
    rw [h₁, h₂]

/-- **The outputs depend only on the two half-counts.** The 64 outputs at `x` are `gateBits a₁ a₂`,
where `a₁` and `a₂` count the true inputs of the two halves. -/
theorem eval_digit64 (x : Fin 32 ⊕ Fin 32 → Bool) :
    digit64Outs.map (fun f => f.eval x) = gateBits (wt (x ∘ Sum.inl)) (wt (x ∘ Sum.inr)) := by
  rw [digit64Outs, List.map_flatMap, gateBits]
  congr 1
  funext b
  exact eval_bandOuts b x

/-- Every band holds as many marks as the same positions of a sorted word:
`min(g, a₁ + a₂ + 1 - k')`, for all half-counts `a₁, a₂ ≤ 32`. -/
theorem bandBits_count : ∀ a₁ < 33, ∀ a₂ < 33, ∀ b ∈ bands64,
    (bandBits a₁ a₂ b).count true = min b.2.1 (a₁ + a₂ + 1 - b.1) := by
  decide +kernel

/-- The finite check behind conservation and equation (digit), for all half-counts. -/
theorem gateBits_check : ∀ a₁ < 33, ∀ a₂ < 33, (gateBits a₁ a₂).count true = a₁ + a₂ ∧
    weightedSum (gateBits a₁ a₂) digit64Weights ≤ (a₁ + a₂) ^ 2 := by
  decide +kernel

theorem wt_half_lt (y : Fin 32 → Bool) : wt y < 33 := by
  have := wt_le_card y
  rw [Fintype.card_fin] at this
  omega

/-- **Conservation** for every Boolean input. -/
theorem count_digit64 (x : Fin 32 ⊕ Fin 32 → Bool) :
    (digit64Outs.map fun f => f.eval x).count true = wt x := by
  rw [eval_digit64, wt_sum]
  exact (gateBits_check _ (wt_half_lt _) _ (wt_half_lt _)).1

/-- **Equation (digit)** for every Boolean input, with the band weights. -/
theorem square_digit64 (x : Fin 32 ⊕ Fin 32 → Bool) :
    (List.zipWith (fun f d => if f.eval x then d else 0) digit64Outs digit64Weights).sum ≤
      wt x ^ 2 := by
  have h : List.zipWith (fun f d => if f.eval x then d else 0) digit64Outs digit64Weights =
      List.zipWith (fun b d => if b then d else 0) (digit64Outs.map fun f => f.eval x)
        digit64Weights := by
    rw [List.zipWith_map_left]
  rw [h, eval_digit64, wt_sum]
  exact (gateBits_check _ (wt_half_lt _) _ (wt_half_lt _)).2

theorem length_digit64Outs : digit64Outs.length = 64 := by
  simp [digit64Outs, bands64, bandOuts]

theorem length_digit64Weights : digit64Weights.length = 64 := by
  decide

/-- **The 64-output digit operation** of the manuscript, §8.4. -/
def digit64 : DigitOp (Fin 32 ⊕ Fin 32) where
  outs := digit64Outs
  ds := digit64Weights
  length_outs := by rw [length_digit64Outs]; simp
  length_ds := by rw [length_digit64Outs, length_digit64Weights]
  one_le_ds := by decide
  conserve := count_digit64
  square := square_digit64

/-! ### Leaf counts -/

/-- The leaf counts of the 64 outputs, `(64 m_j)`, as computed by `verify_two_stop_ranks.py`. -/
def digit64Costs : List ℕ :=
  [64, 384, 896, 2240, 3520, 7688, 5568, 10980, 10980, 16128, 26756, 18848, 18848, 26756, 28324,
    28224, 28324, 27712, 27616, 27616, 27712, 20864, 20416, 20128, 19684, 19400, 19684, 20128,
    20416, 20864, 21088, 20992, 21088, 16544, 16096, 16000, 16096, 16544, 16420, 16324, 16224,
    16192, 16544, 16544, 16192, 16224, 16324, 16420, 15648, 15524, 15264, 7264, 7488, 7488, 7264,
    15264, 15524, 15648, 3172, 1120, 1120, 3172, 384, 64]

theorem leaves_residueTest (r g t : ℕ) :
    (residueTest r g t).leaves =
      ((residueTerms r g t).map fun i => table32.getD i 0 + table32.getD (r - i) 0).sum := by
  simp only [residueTest, leaves_bigOr, List.map_map, Function.comp_def, leaves, leaves_rename,
    leaves_rank32]

/-- The leaf counts of one band of `bands64`, from the tables `S_32` and `S_64`. Only for those
bands: an exact singleton reads `table64` at `min k (65 - k)`, which holds `S_64` for ranks at
most five, so other exact singletons (not used) would get wrong counts (`leaves_bandOuts` assumes
membership in `bands64`). -/
def bandCosts : ℕ × ℕ × ℕ × BandRule → List ℕ
  | (k, _, _, .exact) => [table64.getD (min k (65 - k)) 0]
  | (k, g, _, .direct) => (List.range g).map fun t =>
      ((residueTerms k g t).map fun i => table32.getD i 0 + table32.getD (k - i) 0).sum
  | (k, g, _, .dual) => (List.range g).map fun t =>
      ((residueTerms (66 - k - g) g t).map fun i =>
        table32.getD i 0 + table32.getD (66 - k - g - i) 0).sum

theorem leaves_bandOuts {b : ℕ × ℕ × ℕ × BandRule} (hb : b ∈ bands64) :
    (bandOuts b).map Formula.leaves = bandCosts b := by
  obtain ⟨k, g, d, rule⟩ := b
  cases rule
  · have hk : k ≤ 5 ∨ k = 63 ∨ k = 64 := by
      simp only [bands64, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
        List.not_mem_nil, or_false, false_or] at hb
      omega
    simp only [bandOuts, bandCosts, List.map_cons, List.map_nil, leaves_rename, List.cons.injEq,
      and_true]
    rcases hk with hk | rfl | rfl
    · rw [leaves_rank64 k hk, min_eq_left (by omega)]
    · rw [show (63 : ℕ) = 65 - 2 from rfl, leaves_rank64_top (by norm_num) (by norm_num),
        leaves_rank64 2 (by norm_num)]
      rfl
    · rw [show (64 : ℕ) = 65 - 1 from rfl, leaves_rank64_top (by norm_num) (by norm_num),
        leaves_rank64 1 (by norm_num)]
      rfl
  · simp only [bandOuts, bandCosts, List.map_map, Function.comp_def, leaves_residueTest]
  · simp only [bandOuts, bandCosts, List.map_map, Function.comp_def, leaves_dual,
      leaves_residueTest]

theorem flatMap_congr_mem {β γ : Type*} {l : List β} {f g : β → List γ}
    (h : ∀ b ∈ l, f b = g b) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h b (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **The leaf counts of the 64 outputs** are the vector `(64 m_j)` of the manuscript's
calculation. -/
theorem leaves_digit64 : digit64Outs.map Formula.leaves = digit64Costs := by
  rw [digit64Outs, List.map_flatMap, flatMap_congr_mem fun b hb => leaves_bandOuts hb]
  decide

/-- **The 64 outputs together have 966 032 leaves** (manuscript §8.4). -/
theorem sum_leaves_digit64 : (digit64Outs.map Formula.leaves).sum = 966032 := by
  rw [leaves_digit64]
  decide

theorem leaves_digit64_outs : digit64.outs.map Formula.leaves = digit64Costs :=
  leaves_digit64

theorem ds_digit64 : digit64.ds = digit64Weights := rfl

end ExplicitMajority
