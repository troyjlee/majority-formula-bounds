import ExplicitMajority.Ranks.SignedRank
import ExplicitMajority.Ranks.Search
import ExplicitMajority.Ranks.Relabel

/-!
# The local gates of Lemma 4, as computable formulas

Manuscript, Lemma 4 (Ranks near an end). The formulas that later constructions print:
* `thresholdGate Q θ`: the formula for `[θ ≤ |x|]` found by the search `smallestFormula`. It has
  at most as many leaves as any formula for the threshold, so at most `C Q^γ`
  (`leaves_thresholdGate_le`).
* `edgeRankFor Q θ c`: the threshold gate, cyclically relabeled to minimize the cost `c`. Its cost
  is at most `C S h^(γ-1) log²(2Q)`, with `S = ∑ c` and `h = min θ (Q + 1 - θ)`
  (`charge_edgeRankFor_le`), and at most `C S Q^(γ-1)` (`charge_edgeRankFor_le_pow`).
* `signedRankFor Q K t c`: the signed rank found by the search, with each column relabeled to
  minimize the cost. Its cost is at most `C S K^(γ-1) log²(2Q)` (`charge_signedRankFor_le`).

With the costs `c i = 1` the cost is the number of leaves, so these bounds contain the leaf bounds
of Lemma 4 with `Q` in place of `S`.
-/

namespace ExplicitMajority

open Formula

/-- Every monotone function has a formula: the OR, over the inputs it accepts, of the AND of
their true variables. -/
theorem exists_formula_of_monotone {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → Bool) → Bool) (hg : ∀ x y : α → Bool, (∀ i, x i = true → y i = true) →
      g x = true → g y = true) : ∃ f : Formula α, ∀ x, f.eval x = g x := by
  classical
  let term : (α → Bool) → Formula α := fun x =>
    bigAnd (((Finset.univ.filter fun i => x i = true).toList).map Formula.var)
  have hterm : ∀ x y, (term x).eval y = decide (∀ i, x i = true → y i = true) := by
    intro x y
    simp only [term, eval_bigAnd, List.all_map]
    by_cases h : ∀ i, x i = true → y i = true
    · rw [decide_eq_true h, List.all_eq_true]
      intro i hi
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simpa using h i hi
    · rw [decide_eq_false h, Bool.eq_false_iff]
      intro hc
      rw [List.all_eq_true] at hc
      exact h fun i hi => by
        simpa using hc i (by simp [hi])
  refine ⟨bigOr (((Finset.univ.filter fun x => g x = true).toList).map term), fun y => ?_⟩
  simp only [eval_bigOr, List.any_map]
  by_cases hy : g y = true
  · rw [hy, List.any_eq_true]
    exact ⟨y, by simp [hy], by simp [hterm]⟩
  · rw [Bool.eq_false_iff.mpr hy, Bool.eq_false_iff]
    intro hc
    obtain ⟨x, hx, hxy⟩ := List.any_eq_true.mp hc
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Function.comp_apply, hterm, decide_eq_true_eq] at hxy
    exact hy (hg x y hxy hx)

theorem weight_mono {Q : ℕ} {x y : Fin Q → Bool} (h : ∀ i, x i = true → y i = true) :
    weight x ≤ weight y :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi

/-! ### Thresholds -/

/-- The formula for the threshold `[θ ≤ |x|]` on `Q` inputs found by the search. -/
def thresholdGate (Q θ : ℕ) : Formula (Fin Q) :=
  smallestFormula (List.finRange Q) List.mem_finRange (fun x => decide (θ ≤ weight x))
    ⟨atLeast Q θ, eval_atLeast Q θ⟩

theorem eval_thresholdGate (Q θ : ℕ) (x : Fin Q → Bool) :
    (thresholdGate Q θ).eval x = decide (θ ≤ weight x) :=
  eval_smallestFormula _ _ _ _ x

/-- The threshold gate has at most as many leaves as any formula for its threshold. -/
theorem leaves_thresholdGate_le_of_eval {Q θ : ℕ} {f : Formula (Fin Q)}
    (hf : ∀ x, f.eval x = decide (θ ≤ weight x)) : (thresholdGate Q θ).leaves ≤ f.leaves :=
  leaves_smallestFormula_le _ _ _ _ hf

/-- **Lemma 4, any threshold, computably.** The threshold gate has at most `C Q^γ` leaves. -/
theorem leaves_thresholdGate_le : ∃ C : ℝ, 0 < C ∧ ∀ Q θ : ℕ,
    ((thresholdGate Q θ).leaves : ℝ) ≤ C * (Q : ℝ) ^ γ := by
  obtain ⟨C, hC, h⟩ := exists_threshold_le_pow
  refine ⟨C, hC, fun Q θ => ?_⟩
  obtain ⟨f, hf, hfl⟩ := h Q θ
  exact (Nat.cast_le.mpr (leaves_thresholdGate_le_of_eval hf)).trans hfl

/-- The edge rank for the input costs `c`: the threshold gate, cyclically relabeled to minimize
the cost. -/
def edgeRankFor (Q θ : ℕ) (c : Fin Q → ℕ) : Formula (Fin Q) :=
  bestRename (rotations Q) c (thresholdGate Q θ)

theorem eval_edgeRankFor (Q θ : ℕ) (c : Fin Q → ℕ) (x : Fin Q → Bool) :
    (edgeRankFor Q θ c).eval x = decide (θ ≤ weight x) := by
  rw [edgeRankFor, eval_bestRename, eval_thresholdGate]
  intro s hs y
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
  have : NeZero Q := ⟨fun h => by subst h; exact r.elim0⟩
  rw [eval_thresholdGate, eval_thresholdGate, weight_comp_rotate]

/-- **Lemma 4, edge ranks with input costs.** For input costs `c` with total `S`, the edge rank
costs at most `C S h^(γ-1) log²(2Q)`, where `h = min θ (Q + 1 - θ)`. -/
theorem charge_edgeRankFor_le : ∃ C : ℝ, 0 < C ∧ ∀ (Q θ : ℕ) (c : Fin Q → ℕ),
    (((edgeRankFor Q θ c).charge c : ℕ) : ℝ) ≤
      C * ((∑ i, c i : ℕ) : ℝ) * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
        Real.log (2 * Q) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_edgeRank
  refine ⟨C, hC, fun Q θ c => ?_⟩
  obtain ⟨f, hf, hfl⟩ := h Q θ
  have h1 := charge_bestRename_rotations c (thresholdGate Q θ)
  have h2 := leaves_thresholdGate_le_of_eval hf
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    have : (edgeRankFor 0 θ c).charge c = 0 := by
      have key : ∀ g : Formula (Fin 0), g.charge c = 0 := by
        intro g
        induction g with
        | var i => exact i.elim0
        | const b => rfl
        | and f g ihf ihg => simp [ihf, ihg]
        | or f g ihf ihg => simp [ihf, ihg]
      exact key _
    rw [this, Nat.cast_zero]
    positivity
  · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h3 : (Q : ℝ) * ((edgeRankFor Q θ c).charge c : ℕ) ≤
        ((∑ i, c i : ℕ) : ℝ) * (f.leaves : ℝ) := by
      have : Q * (edgeRankFor Q θ c).charge c ≤ (∑ i, c i) * f.leaves :=
        h1.trans (Nat.mul_le_mul_left _ h2)
      exact_mod_cast this
    have hS : (0 : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : ((∑ i, c i : ℕ) : ℝ) * (f.leaves : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) *
        (C * Q * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2) :=
      mul_le_mul_of_nonneg_left hfl hS
    have h5 : (Q : ℝ) * ((edgeRankFor Q θ c).charge c : ℕ) ≤ (Q : ℝ) *
        (C * ((∑ i, c i : ℕ) : ℝ) * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
          Real.log (2 * Q) ^ 2) := by
      refine h3.trans (h4.trans (le_of_eq ?_))
      ring
    exact le_of_mul_le_mul_left h5 hQ'

/-- **Lemma 4, any threshold with input costs.** For input costs `c` with total `S`, the same
relabeled gate costs at most `C S Q^(γ-1)`. -/
theorem charge_edgeRankFor_le_pow : ∃ C : ℝ, 0 < C ∧ ∀ (Q θ : ℕ) (c : Fin Q → ℕ),
    (((edgeRankFor Q θ c).charge c : ℕ) : ℝ) ≤ C * ((∑ i, c i : ℕ) : ℝ) * (Q : ℝ) ^ (γ - 1) := by
  obtain ⟨C, hC, h⟩ := leaves_thresholdGate_le
  refine ⟨C, hC, fun Q θ c => ?_⟩
  have h1 := charge_bestRename_rotations c (thresholdGate Q θ)
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    have : (edgeRankFor 0 θ c).charge c = 0 := by
      have key : ∀ g : Formula (Fin 0), g.charge c = 0 := by
        intro g
        induction g with
        | var i => exact i.elim0
        | const b => rfl
        | and f g ihf ihg => simp [ihf, ihg]
        | or f g ihf ihg => simp [ihf, ihg]
      exact key _
    rw [this, Nat.cast_zero]
    have hγ := Valiant.gamma_sub_two_pos
    positivity
  · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h3 : (Q : ℝ) * ((edgeRankFor Q θ c).charge c : ℕ) ≤
        ((∑ i, c i : ℕ) : ℝ) * ((thresholdGate Q θ).leaves : ℝ) := by
      exact_mod_cast h1
    have hS : (0 : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left (h Q θ) hS
    have hpow : (Q : ℝ) ^ γ = (Q : ℝ) ^ (γ - 1) * Q := by
      rw [← Real.rpow_add_one hQ'.ne']
      congr 1
      ring
    have h5 : (Q : ℝ) * ((edgeRankFor Q θ c).charge c : ℕ) ≤
        (Q : ℝ) * (C * ((∑ i, c i : ℕ) : ℝ) * (Q : ℝ) ^ (γ - 1)) := by
      refine h3.trans (h4.trans (le_of_eq ?_))
      rw [hpow]
      ring
    exact le_of_mul_le_mul_left h5 hQ'

/-! ### Signed ranks -/

/-- The variables of two columns. -/
def colVars (Q : ℕ) : List (Fin Q ⊕ Fin Q) :=
  (List.finRange Q).map Sum.inl ++ (List.finRange Q).map Sum.inr

theorem mem_colVars {Q : ℕ} (v : Fin Q ⊕ Fin Q) : v ∈ colVars Q := by
  rcases v with j | j
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

/-- The signed rank `[t ≤ min(u, K) - min(w, K)]`, where `u` counts the ones of the low column and
`w` the zeros of the high column. -/
def signedTarget (Q K : ℕ) (t : ℤ) (x : Fin Q ⊕ Fin Q → Bool) : Bool :=
  decide (t ≤ (min (weight (x ∘ Sum.inl)) K : ℤ) - (min (weight fun j => !x (Sum.inr j)) K : ℤ))

theorem signedTarget_mono (Q K : ℕ) (t : ℤ) (x y : Fin Q ⊕ Fin Q → Bool)
    (h : ∀ v, x v = true → y v = true) (hx : signedTarget Q K t x = true) :
    signedTarget Q K t y = true := by
  simp only [signedTarget, decide_eq_true_eq] at hx ⊢
  have h1 : weight (x ∘ Sum.inl) ≤ weight (y ∘ Sum.inl) := weight_mono fun j => h (Sum.inl j)
  have h2 : weight (fun j => !y (Sum.inr j)) ≤ weight (fun j => !x (Sum.inr j)) :=
    weight_mono fun j hj => by
      cases hx' : x (Sum.inr j)
      · rfl
      · have := h _ hx'
        simp [this] at hj
  omega

/-- The signed rank found by the search. -/
def signedRankGate (Q K : ℕ) (t : ℤ) : Formula (Fin Q ⊕ Fin Q) :=
  smallestFormula (colVars Q) mem_colVars (signedTarget Q K t)
    (exists_formula_of_monotone _ (signedTarget_mono Q K t))

/-- The signed rank for the input costs `c`: the searched formula with each column relabeled to
minimize the cost. -/
def signedRankFor (Q K : ℕ) (t : ℤ) (c : Fin Q ⊕ Fin Q → ℕ) : Formula (Fin Q ⊕ Fin Q) :=
  bestRename (blockRotations Q) c (signedRankGate Q K t)

theorem eval_signedRankFor (Q K : ℕ) (t : ℤ) (c : Fin Q ⊕ Fin Q → ℕ) (x : Fin Q ⊕ Fin Q → Bool) :
    (signedRankFor Q K t c).eval x = decide (t ≤
      (min (weight (x ∘ Sum.inl)) K : ℤ) - (min (weight fun j => !x (Sum.inr j)) K : ℤ)) := by
  rw [signedRankFor, eval_bestRename]
  · exact eval_smallestFormula _ _ _ _ x
  intro s hs y
  obtain ⟨r₁, -, hs'⟩ := List.mem_flatMap.mp hs
  obtain ⟨r₂, -, rfl⟩ := List.mem_map.mp hs'
  have : NeZero Q := ⟨fun h => by subst h; exact r₁.elim0⟩
  rw [signedRankGate, eval_smallestFormula, eval_smallestFormula]
  simp only [signedTarget]
  have h1 : weight ((y ∘ Sum.map (fun i => i + r₁) fun i => i + r₂) ∘ Sum.inl) =
      weight (y ∘ Sum.inl) := weight_comp_rotate (y ∘ Sum.inl) r₁
  have h2 : weight (fun j => !(y ∘ Sum.map (fun i => i + r₁) fun i => i + r₂) (Sum.inr j)) =
      weight (fun j => !y (Sum.inr j)) :=
    weight_comp_rotate (fun j => !y (Sum.inr j)) r₂
  rw [h1, h2]

/-- **Lemma 4, signed ranks with input costs.** For input costs `c` on the two columns with total
`S`, the signed rank costs at most `C S K^(γ-1) log²(2Q)`. -/
theorem charge_signedRankFor_le : ∃ C : ℝ, 0 < C ∧ ∀ (Q K : ℕ) (t : ℤ)
    (c : Fin Q ⊕ Fin Q → ℕ), K ≤ Q → 1 - (K : ℤ) ≤ t → t ≤ K →
    (((signedRankFor Q K t c).charge c : ℕ) : ℝ) ≤
      C * ((∑ i, c i : ℕ) : ℝ) * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_signedRank
  refine ⟨C, hC, fun Q K t c hKQ ht1 ht2 => ?_⟩
  obtain ⟨f, hf, hfl⟩ := h Q K t hKQ ht1 ht2
  have h1 := charge_bestRename_blockRotations c (signedRankGate Q K t)
  have h2 : (signedRankGate Q K t).leaves ≤ f.leaves :=
    leaves_smallestFormula_le _ _ _ _ hf
  have hK1 : 1 ≤ K := by omega
  have hQ : 0 < Q := by omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h3 : (Q : ℝ) * ((signedRankFor Q K t c).charge c : ℕ) ≤
      ((∑ i, c i : ℕ) : ℝ) * (f.leaves : ℝ) := by
    have : Q * (signedRankFor Q K t c).charge c ≤ (∑ i, c i) * f.leaves :=
      h1.trans (Nat.mul_le_mul_left _ h2)
    exact_mod_cast this
  have hS : (0 : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : ((∑ i, c i : ℕ) : ℝ) * (f.leaves : ℝ) ≤ ((∑ i, c i : ℕ) : ℝ) *
      (C * Q * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2) := mul_le_mul_of_nonneg_left hfl hS
  have h5 : (Q : ℝ) * ((signedRankFor Q K t c).charge c : ℕ) ≤ (Q : ℝ) *
      (C * ((∑ i, c i : ℕ) : ℝ) * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2) := by
    refine h3.trans (h4.trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_left h5 hQ'

end ExplicitMajority
