import ExplicitMajority.Ranks.ThirdRank
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rank formulas: counting, splitting and duality

Manuscript, §8.3 "Small rank formulas". A *rank family* on a finite type `α` is a function
`F : ℕ → Formula α` such that `F k` accepts exactly the inputs with at least `k` true bits
(`IsRankFam`). The constructors used for every finite rank formula are proved sound once:

* `splitSum n₁ n₂ F G k`, the two-group split `[a₁ + a₂ ≥ k] = ⋁_i [a₁ ≥ i] ∧ [a₂ ≥ k - i]` over
  the feasible `k - n₂ ≤ i ≤ min k n₁` (`isRankFam_splitSum`); `splitFin` is the same on
  `Fin (n₁ + n₂)`;
* `symFam n F`, which takes the ranks above the middle from the dual formulas,
  `[k ≤ |x|] = ¬[n + 1 - k ≤ #zeros]` (`isRankFam_symFam`);
* overriding chosen ranks by other correct formulas (`isRankFam_ite`).

`wt x` counts the true inputs of `x : α → Bool`; on `Fin n` it is `weight`. The leaf counts of
the constructors are `leaves_splitSum` and `leaves_symFam`.
-/

namespace ExplicitMajority

open Formula

section Count

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The number of true inputs. On `Fin n` it is `weight` (`wt_eq_weight`). -/
def wt (x : α → Bool) : ℕ := (Finset.univ.filter fun a => x a = true).card

theorem wt_eq_weight {n : ℕ} (x : Fin n → Bool) : wt x = weight x := rfl

theorem wt_le_card (x : α → Bool) : wt x ≤ Fintype.card α :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem wt_comp_equiv (e : α ≃ β) (x : β → Bool) : wt (x ∘ e) = wt x :=
  Finset.card_equiv e fun a => by simp

theorem wt_sum (x : α ⊕ β → Bool) : wt x = wt (x ∘ Sum.inl) + wt (x ∘ Sum.inr) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_sum_type _

theorem wt_not (x : α → Bool) : wt (fun a => !x a) = Fintype.card α - wt x := by
  have h : wt (fun a => !x a) + wt x = Fintype.card α := by
    simp only [wt, Finset.card_filter, ← Finset.sum_add_distrib]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases x a <;> simp
  omega

theorem wt_sigma {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (x : (Σ i, γ i) → Bool) : wt x = ∑ i, wt fun b => x ⟨i, b⟩ := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_sigma _

/-- The count of a decided predicate is the number of elements satisfying it. -/
theorem wt_decide (p : α → Prop) [DecidablePred p] :
    wt (fun a => decide (p a)) = (Finset.univ.filter p).card := by
  simp [wt]

end Count

/-- Reading a list past its end gives the default. -/
theorem getD_of_length_le {γ : Type*} {l : List γ} {i : ℕ} (d : γ) (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- `F` is a family of rank formulas on `α`: for every `k`, `F k` accepts exactly the inputs with
at least `k` true bits. -/
def IsRankFam {α : Type*} [Fintype α] (F : ℕ → Formula α) : Prop :=
  ∀ k x, (F k).eval x = decide (k ≤ wt x)

/-- Replacing the ranks `k` with `p k` by other correct formulas keeps a rank family. -/
theorem isRankFam_ite {α : Type*} [Fintype α] {F : ℕ → Formula α} (hF : IsRankFam F)
    (p : ℕ → Prop) [DecidablePred p] {f : ℕ → Formula α}
    (hf : ∀ k, p k → ∀ x, (f k).eval x = decide (k ≤ wt x)) :
    IsRankFam fun k => if p k then f k else F k := by
  intro k x
  dsimp only
  split_ifs with h
  · exact hf k h x
  · exact hF k x

/-! ### The two-group split -/

section Split

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The feasible `i` in the split of rank `k` over groups of sizes `n₁` and `n₂`:
`k - n₂ ≤ i ≤ min k n₁`. -/
def splitRange (n₁ n₂ k : ℕ) : List ℕ := List.range' (k - n₂) (min k n₁ + 1 - (k - n₂))

theorem mem_splitRange {n₁ n₂ k i : ℕ} : i ∈ splitRange n₁ n₂ k ↔ k - n₂ ≤ i ∧ i ≤ min k n₁ := by
  rw [splitRange, List.mem_range'_1]
  omega

/-- **The two-group split.** `[a₁ + a₂ ≥ k]` as the OR over the feasible `i` of
`[a₁ ≥ i] ∧ [a₂ ≥ k - i]`, where `a₁` and `a₂` count the true inputs of the two groups. -/
def splitSum (n₁ n₂ : ℕ) (F : ℕ → Formula α) (G : ℕ → Formula β) (k : ℕ) : Formula (α ⊕ β) :=
  bigOr ((splitRange n₁ n₂ k).map fun i => .and ((F i).rename Sum.inl) ((G (k - i)).rename Sum.inr))

omit [Fintype α] [Fintype β] in
theorem eval_splitSum (n₁ n₂ : ℕ) (F : ℕ → Formula α) (G : ℕ → Formula β) (k : ℕ)
    (x : α ⊕ β → Bool) :
    (splitSum n₁ n₂ F G k).eval x = (splitRange n₁ n₂ k).any fun i =>
      (F i).eval (x ∘ Sum.inl) && (G (k - i)).eval (x ∘ Sum.inr) := by
  simp only [splitSum, eval_bigOr, List.any_map, Function.comp_def, eval, eval_rename]

/-- **The split is sound.** -/
theorem isRankFam_splitSum {n₁ n₂ : ℕ} {F : ℕ → Formula α} {G : ℕ → Formula β}
    (hF : IsRankFam F) (hG : IsRankFam G) (h₁ : Fintype.card α = n₁)
    (h₂ : Fintype.card β = n₂) : IsRankFam (splitSum n₁ n₂ F G) := by
  intro k x
  have hF' : ∀ i y, (F i).eval y = decide (i ≤ wt y) := hF
  have hG' : ∀ i y, (G i).eval y = decide (i ≤ wt y) := hG
  rw [eval_splitSum, wt_sum]
  have ha := wt_le_card (x ∘ Sum.inl)
  have hb := wt_le_card (x ∘ Sum.inr)
  rw [h₁] at ha
  rw [h₂] at hb
  simp only [hF', hG']
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [mem_splitRange] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · intro hk
    refine ⟨min k (wt (x ∘ Sum.inl)), mem_splitRange.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

omit [Fintype α] [Fintype β] in
theorem leaves_splitSum (n₁ n₂ : ℕ) (F : ℕ → Formula α) (G : ℕ → Formula β) (k : ℕ) :
    (splitSum n₁ n₂ F G k).leaves =
      ((splitRange n₁ n₂ k).map fun i => (F i).leaves + (G (k - i)).leaves).sum := by
  simp [splitSum, List.map_map, Function.comp_def]

end Split

/-- The split on `Fin (n₁ + n₂)`: the first `n₁` inputs form the first group. -/
def splitFin {n₁ n₂ : ℕ} (F : ℕ → Formula (Fin n₁)) (G : ℕ → Formula (Fin n₂)) (k : ℕ) :
    Formula (Fin (n₁ + n₂)) :=
  (splitSum n₁ n₂ F G k).rename finSumFinEquiv

theorem isRankFam_splitFin {n₁ n₂ : ℕ} {F : ℕ → Formula (Fin n₁)} {G : ℕ → Formula (Fin n₂)}
    (hF : IsRankFam F) (hG : IsRankFam G) : IsRankFam (splitFin F G) := by
  intro k x
  rw [splitFin, eval_rename]
  have := isRankFam_splitSum hF hG (Fintype.card_fin n₁) (Fintype.card_fin n₂) k
    (x ∘ finSumFinEquiv)
  rw [wt_comp_equiv] at this
  exact this

theorem leaves_splitFin {n₁ n₂ : ℕ} (F : ℕ → Formula (Fin n₁)) (G : ℕ → Formula (Fin n₂))
    (k : ℕ) :
    (splitFin F G k).leaves =
      ((splitRange n₁ n₂ k).map fun i => (F i).leaves + (G (k - i)).leaves).sum := by
  rw [splitFin, leaves_rename, leaves_splitSum]

/-! ### Duality -/

section Dual

variable {α : Type*} [Fintype α]

/-- Ranks above the middle by duality: for `k > (n + 1) / 2`, `[k ≤ |x|]` is the dual of the
formula for rank `n + 1 - k`, which tests `n + 1 - k` zeros. -/
def symFam (n : ℕ) (F : ℕ → Formula α) (k : ℕ) : Formula α :=
  if k ≤ (n + 1) / 2 then F k else (F (n + 1 - k)).dual

/-- **Duality is sound.** -/
theorem isRankFam_symFam {n : ℕ} {F : ℕ → Formula α} (hF : IsRankFam F)
    (h : Fintype.card α = n) : IsRankFam (symFam n F) := by
  intro k x
  unfold symFam
  split_ifs with hk
  · exact hF k x
  · have hw := wt_le_card x
    rw [h] at hw
    rw [eval_dual, hF, wt_not, h, ← decide_not, decide_eq_decide]
    omega

omit [Fintype α] in
theorem leaves_symFam (n : ℕ) (F : ℕ → Formula α) (k : ℕ) :
    (symFam n F k).leaves =
      if k ≤ (n + 1) / 2 then (F k).leaves else (F (n + 1 - k)).leaves := by
  unfold symFam
  split_ifs <;> simp [leaves_dual]

omit [Fintype α] in
/-- The leaf count of a symmetrized family, from the counts of the ranks up to the middle and a
table `t` that is symmetric (`t[k] = t[n + 1 - k]`) and has `n + 1` entries. -/
theorem leaves_symFam_eq {n : ℕ} {F : ℕ → Formula α} {t : List ℕ} (hlen : t.length = n + 1)
    (hsym : ∀ k ≤ n + 1, t.getD k 0 = t.getD (n + 1 - k) 0)
    (hbase : ∀ k ≤ (n + 1) / 2, (F k).leaves = t.getD k 0) (k : ℕ) :
    (symFam n F k).leaves = t.getD k 0 := by
  rw [leaves_symFam]
  split_ifs with h
  · exact hbase k h
  · rw [hbase (n + 1 - k) (by omega)]
    by_cases hk : k ≤ n + 1
    · exact (hsym k hk).symm
    · have h1 := hsym (n + 1) le_rfl
      rw [Nat.sub_self, getD_of_length_le _ (by omega)] at h1
      rw [Nat.sub_eq_zero_of_le (by omega), ← h1, getD_of_length_le _ (by omega)]

end Dual

/-! ### One input -/

/-- The ranks of one input: `true`, the input itself, then `false`. -/
def rank1 : ℕ → Formula (Fin 1) := fun k =>
  if k = 0 then .const true else if k = 1 then .var 0 else .const false

theorem isRankFam_rank1 : IsRankFam rank1 := by
  intro k x
  have hw : wt x = if x 0 = true then 1 else 0 := by
    rw [wt, Finset.card_filter, Fin.sum_univ_one]
  unfold rank1
  rw [hw]
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = 1
  · subst h1
    cases hx : x 0 <;> simp [hx]
  · simp only [h0, h1, ↓reduceIte, eval]
    split_ifs <;> simp <;> omega

theorem leaves_rank1 (k : ℕ) : (rank1 k).leaves = [0, 1].getD k 0 := by
  unfold rank1
  split_ifs with h0 h1
  · subst h0; rfl
  · subst h1; rfl
  · rw [getD_of_length_le _ (by simp; omega)]
    rfl

end ExplicitMajority
