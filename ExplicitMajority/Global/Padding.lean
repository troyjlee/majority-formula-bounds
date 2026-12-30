import ExplicitMajority.Threshold

/-!
# Padding to the critical layers

Manuscript, §3.1 "Critical layers and marks". Fix `C ≥ n` and pad the `n` inputs with `C - k`
ones and `C - n + k` zeros to `2C` slots. Then `weight x ≥ k` exactly when the padded word has
at least `C` ones (`weight_padWord`). Every word of weight above `C` contains a word of weight
`C`, and every word of weight below `C - 1` is contained in one of weight `C - 1`. Hence a
monotone formula on the slots that accepts every word of weight `C` and rejects every word of
weight `C - 1` decides `weight ≥ C` on all words (`eval_eq_decide_of_critical`). After
substituting the constants it computes the threshold `k` (`eval_subst_padSubst`) without gaining
leaves (`leaves_subst_padSubst_le`).
-/

namespace ExplicitMajority.Global

open Formula

theorem weight_add_weight_not {N : ℕ} (p : Fin N → Bool) :
    weight p + weight (fun i => !p i) = N := by
  simp only [weight, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  have h : ∀ i : Fin N, ((if p i = true then 1 else 0) + if (!p i) = true then 1 else 0) = 1 := by
    intro i
    cases p i <;> rfl
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- A word of weight at least `C` contains a word of weight exactly `C`. -/
theorem exists_le_of_le_weight {N C : ℕ} (p : Fin N → Bool) (h : C ≤ weight p) :
    ∃ q : Fin N → Bool, (∀ i, q i = true → p i = true) ∧ weight q = C := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h
  refine ⟨fun i => decide (i ∈ T), fun i hi => ?_, ?_⟩
  · have hiT : i ∈ T := by simpa using hi
    simpa using hT hiT
  · have hfilter : (Finset.univ.filter fun i => decide (i ∈ T) = true) = T := by
      ext i
      simp
    simp only [weight, hfilter, hcard]

/-- A word of weight at most `C ≤ N` is contained in a word of weight exactly `C`. -/
theorem exists_ge_of_weight_le {N C : ℕ} (p : Fin N → Bool) (h : weight p ≤ C) (hC : C ≤ N) :
    ∃ q : Fin N → Bool, (∀ i, p i = true → q i = true) ∧ weight q = C := by
  have hnot := weight_add_weight_not p
  obtain ⟨q', hq', hw⟩ :=
    exists_le_of_le_weight (fun i => !p i) (C := N - C) (by omega)
  refine ⟨fun i => !q' i, fun i hi => ?_, ?_⟩
  · show (!q' i) = true
    cases hq : q' i
    · rfl
    · have := hq' i hq
      simp [hi] at this
  · have := weight_add_weight_not q'
    omega

/-- **Monotone extension from the critical layers.** A monotone formula on `N` slots that accepts
every word of weight `C` and rejects every word of weight `C - 1` decides `weight ≥ C`. -/
theorem eval_eq_decide_of_critical {N C : ℕ} (F : Formula (Fin N)) (hC : 1 ≤ C)
    (hCN : C ≤ N + 1)
    (hacc : ∀ p : Fin N → Bool, weight p = C → F.eval p = true)
    (hrej : ∀ p : Fin N → Bool, weight p + 1 = C → F.eval p = false) (p : Fin N → Bool) :
    F.eval p = decide (C ≤ weight p) := by
  by_cases h : C ≤ weight p
  · obtain ⟨q, hqp, hq⟩ := exists_le_of_le_weight p h
    rw [decide_eq_true h]
    exact eval_mono hqp F (hacc q hq)
  · rw [decide_eq_false h]
    obtain ⟨q, hpq, hq⟩ := exists_ge_of_weight_le p (C := C - 1) (by omega) (by omega)
    have hqF := hrej q (by omega)
    cases hF : F.eval p
    · rfl
    · have := eval_mono hpq F hF
      rw [hqF] at this
      exact absurd this (by decide)

/-- The padded word for the threshold `k`: the inputs in slots `0, …, n - 1`, then `C - k`
ones, then zeros, `2C` slots in all. -/
def padWord (n C k : ℕ) (x : Fin n → Bool) (s : Fin (2 * C)) : Bool :=
  if h : s.val < n then x ⟨s.val, h⟩ else decide (s.val < n + (C - k))

/-- The padding as a substitution: input slots become variables, padding slots constants. -/
def padSubst (n C k : ℕ) (s : Fin (2 * C)) : Formula (Fin n) :=
  if h : s.val < n then .var ⟨s.val, h⟩ else .const (decide (s.val < n + (C - k)))

theorem eval_padSubst (n C k : ℕ) (x : Fin n → Bool) (s : Fin (2 * C)) :
    (padSubst n C k s).eval x = padWord n C k x s := by
  unfold padSubst padWord
  split <;> rfl

/-- The padded word has `weight x + (C - k)` ones. -/
theorem weight_padWord {n C k : ℕ} (hn : n ≤ C) (x : Fin n → Bool) :
    weight (padWord n C k x) = weight x + (C - k) := by
  let g : ℕ → ℕ := fun i =>
    if h : i < n then (if x ⟨i, h⟩ = true then 1 else 0) else if i < n + (C - k) then 1 else 0
  have hg : ∀ s : Fin (2 * C), (if padWord n C k x s = true then 1 else 0) = g s := by
    intro s
    simp only [padWord, g]
    split <;> simp
  have hx : ∀ i : Fin n, (if x i = true then 1 else 0) = g i := by
    intro i
    simp [g, i.isLt]
  have h1 : ∑ i ∈ Finset.Ico n (n + (C - k)), g i = C - k := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [g, show ¬i < n by omega, dite_false, show i < n + (C - k) by omega, ite_true]
  have h2 : ∑ i ∈ Finset.Ico (n + (C - k)) (2 * C), g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    simp only [g, show ¬i < n by omega, dite_false, show ¬i < n + (C - k) by omega, ite_false]
  have h0 : ∑ i ∈ Finset.range n, g i = weight x := by
    rw [← Fin.sum_univ_eq_sum_range, weight, Finset.card_filter]
    exact (Finset.sum_congr rfl fun i _ => hx i).symm
  rw [weight, Finset.card_filter, Finset.sum_congr rfl fun s _ => hg s,
    Fin.sum_univ_eq_sum_range g (2 * C), Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive g (Nat.zero_le (n + (C - k))) (by omega : n + (C - k) ≤ 2 * C),
    ← Finset.sum_Ico_consecutive g (Nat.zero_le n) (by omega : n ≤ n + (C - k)),
    ← Finset.range_eq_Ico, h0, h1, h2]
  omega

/-- If `F` decides `weight ≥ C` on the `2C` slots, substituting the padding computes the
threshold `k ≤ C` on `n ≤ C` inputs. -/
theorem eval_subst_padSubst {n C k : ℕ} (hn : n ≤ C) (hk : k ≤ C) (F : Formula (Fin (2 * C)))
    (hF : ∀ p, F.eval p = decide (C ≤ weight p)) (x : Fin n → Bool) :
    (F.subst (padSubst n C k)).eval x = decide (k ≤ weight x) := by
  rw [eval_subst]
  have hfun : (fun s => (padSubst n C k s).eval x) = padWord n C k x :=
    funext (eval_padSubst n C k x)
  rw [hfun, hF, weight_padWord hn, decide_eq_decide]
  omega

/-- Substituting the padding does not increase the number of leaves. -/
theorem leaves_subst_padSubst_le (n C k : ℕ) (F : Formula (Fin (2 * C))) :
    (F.subst (padSubst n C k)).leaves ≤ F.leaves := by
  rw [leaves_subst, leaves_eq_charge F]
  refine charge_mono (fun s => ?_) F
  unfold padSubst
  split <;> simp

end ExplicitMajority.Global
