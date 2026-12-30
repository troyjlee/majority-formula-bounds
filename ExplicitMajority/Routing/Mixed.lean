import ExplicitMajority.Mixer.RowMixer
import ExplicitMajority.Routing.Estimates
import Mathlib.Algebra.Order.Chebyshev

/-!
# Arriving counts from mixed sources (§7.3, §7.5)

At a pass, every source is cut into bands, and each band is mixed across the baselines by the row
permutations of Lemma 6, the same in every lane. This file turns Lemma 6 (`Mixer.mixer`) into the
variance estimates the signed induction uses.

* `sum_var_le` (Cauchy–Schwarz over bands, "the variance of their sum costs a factor polynomial in
  `T`, since there are only polynomially many bands"): the squared deviations of a sum of `n` count
  vectors are at most `n` times the sum of theirs.
* `mixCount_full`, `mixCount_le_window`, `mixCount_add`, `mixCount_sum_groups`: a fully marked
  common prefix gives every column the same count ("a common reference prefix is fixed by every row
  permutation"); a family inside a window of `n` rows gives every column at most `n` marks (each row
  is a permutation); counts add over consecutive intervals and over groups of columns.
* `deviation_mixer` (§7.3, special sources): for intervals `[0, ℓ_j)` and **any** reference length
  `p`, the mixed counts satisfy `Σ_k (y_k − ȳ)² ≤ 288 (t+1)^5 Σ_j |ℓ_j − p|`: the difference from the
  common reference prefix `[0, p)` is an interval extending in one of two directions from `p`, and
  Lemma 6 applies to each direction. `interval_mixer`: intervals `[lo_j, hi_j)` with references
  `p` (for `lo`) and `q` (for `hi`), `≤ 576 (t+1)^5 (Σ_j |hi_j − q| + Σ_j |lo_j − p|)`.
* `lane_var_eq`, `lane_between_le` (§7.3, "centering globally"): the squared deviations over all
  columns split exactly into the within-lane ones and `N_lane Σ_lanes (lane mean − mean)²`; if the
  lane totals differ by at most `Δ` (by `corner_bound`, the corner distance), the second part is at
  most `#lanes · Δ² / N_lane`.
* `deviation_cube` (§7.5, Lemma "Third moment", its core): for the same mixed intervals,
  `Σ_k |y_k − ȳ|³ ≤ 1152 (t+1)^7 Σ_j (ℓ_j − p)²`: grouping the deviations by direction and dyadic
  length `[2^g, 2^{g+1})`, each group lies in a window of `2^{g+1}` rows, so its centered counts are
  at most `2^{g+1}` and its second moment is at most `144 (t+1)^5` times its marks.
-/

namespace ExplicitMajority

namespace Routing

open Finset Mixer

/-! ### Cauchy–Schwarz over bands -/

/-- The squared deviations of a sum of count vectors: at most the number of summands times the sum
of their squared deviations. -/
theorem sum_var_le {β κ : Type*} [Fintype κ] (s : Finset β) (y : β → κ → ℝ) (m : β → ℝ) :
    ∑ k, (∑ b ∈ s, y b k - ∑ b ∈ s, m b) ^ 2 ≤ s.card * ∑ b ∈ s, ∑ k, (y b k - m b) ^ 2 := by
  have h := sum_sq_sum_le s (fun b k => y b k - m b)
  simpa [sum_sub_distrib] using h

/-! ### Counting the marks of a mixed family -/

variable {w : ℕ}

theorem sum_filter_perm_eq (π : ℕ → Equiv.Perm (Fin w)) (S : Finset ℕ) (k : Fin w) :
    ∑ j, (S.filter fun i => π i j = k).card = S.card := by
  simp only [card_filter]
  rw [sum_comm]
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun i _ => ?_
  have : ∀ j, (π i j = k) ↔ j = (π i).symm k := fun j => (Equiv.eq_symm_apply (π i)).symm
  simp only [this, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **A fully marked common prefix** `[a, a + n)` gives every column exactly `n` marks. -/
theorem mixCount_full (π : ℕ → Equiv.Perm (Fin w)) (a n : ℕ) (k : Fin w) :
    mixCount π (fun _ => a) (fun _ => n) k = n := by
  unfold mixCount
  rw [sum_filter_perm_eq, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- **A family inside a window** of `n` rows gives every column at most `n` marks. -/
theorem mixCount_le_window (π : ℕ → Equiv.Perm (Fin w)) (lo len : Fin w → ℕ) {a n : ℕ}
    (h : ∀ j, len j ≠ 0 → a ≤ lo j ∧ lo j + len j ≤ a + n) (k : Fin w) :
    mixCount π lo len k ≤ n := by
  unfold mixCount
  calc ∑ j, ((Ico (lo j) (lo j + len j)).filter fun i => π i j = k).card
      ≤ ∑ j, ((Ico a (a + n)).filter fun i => π i j = k).card := by
        refine sum_le_sum fun j _ => card_le_card fun i hi => ?_
        simp only [mem_filter, mem_Ico] at hi ⊢
        have hj : len j ≠ 0 := by omega
        have := h j hj
        exact ⟨⟨by omega, by omega⟩, hi.2⟩
    _ = n := by rw [sum_filter_perm_eq, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Counts add over consecutive intervals. -/
theorem mixCount_add (π : ℕ → Equiv.Perm (Fin w)) (lo len len' : Fin w → ℕ) (k : Fin w) :
    mixCount π lo len k + mixCount π (fun j => lo j + len j) len' k =
      mixCount π lo (fun j => len j + len' j) k := by
  unfold mixCount
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  show ((Ico (lo j) (lo j + len j)).filter fun i => π i j = k).card +
      ((Ico (lo j + len j) (lo j + len j + len' j)).filter fun i => π i j = k).card =
    ((Ico (lo j) (lo j + (len j + len' j))).filter fun i => π i j = k).card
  rw [← card_union_of_disjoint, ← filter_union, Ico_union_Ico_eq_Ico (by omega) (by omega),
    add_assoc]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)

/-- Counts add over groups of columns. -/
theorem mixCount_sum_groups {γ : Type*} [DecidableEq γ] (π : ℕ → Equiv.Perm (Fin w))
    (lo len : Fin w → ℕ) (G : Finset γ) (grp : Fin w → γ) (hgrp : ∀ j, len j ≠ 0 → grp j ∈ G)
    (k : Fin w) :
    mixCount π lo len k = ∑ g ∈ G, mixCount π lo (fun j => if grp j = g then len j else 0) k := by
  unfold mixCount
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : len j = 0
  · simp [hj]
  · have hmem := hgrp j hj
    have : ∀ g ∈ G, ((Ico (lo j) (lo j + if grp j = g then len j else 0)).filter
        fun i => π i j = k).card =
        if grp j = g then ((Ico (lo j) (lo j + len j)).filter fun i => π i j = k).card else 0 := by
      intro g _
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq]
    simp [hmem]

/-! ### The deviation mixer -/

variable (σ : Fin 3 → Equiv.Perm (Fin w))

/-- The counts of intervals `[0, ℓ_j)` against a reference length `p`: `y + down = p + up`, where
`up` counts the parts `[p, ℓ_j)` above `p` and `down` the missing parts `[ℓ_j, p)` below it. -/
theorem mixCount_split_ref (π : ℕ → Equiv.Perm (Fin w)) (ℓ : Fin w → ℕ) (p : ℕ) (k : Fin w) :
    mixCount π (fun _ => 0) ℓ k + mixCount π ℓ (fun j => p - ℓ j) k =
      p + mixCount π (fun _ => p) (fun j => ℓ j - p) k := by
  have h1 : mixCount π (fun _ => 0) ℓ k + mixCount π ℓ (fun j => p - ℓ j) k =
      mixCount π (fun _ => 0) (fun j => ℓ j + (p - ℓ j)) k := by
    have := mixCount_add π (fun _ => 0) ℓ (fun j => p - ℓ j) k
    simpa only [zero_add] using this
  have h2 : mixCount π (fun _ => 0) (fun _ => p) k + mixCount π (fun _ => p) (fun j => ℓ j - p) k =
      mixCount π (fun _ => 0) (fun j => p + (ℓ j - p)) k := by
    have := mixCount_add π (fun _ => 0) (fun _ => p) (fun j => ℓ j - p) k
    simpa only [zero_add] using this
  have e : (fun j => ℓ j + (p - ℓ j)) = (fun j => p + (ℓ j - p)) := funext fun j => by omega
  rw [h1, e, ← h2, mixCount_full]

/-- The mean of a count vector equals the mean of another one shifted by a constant, when the
pointwise identity `y + d = p + e` holds: `ȳ = p + ē − d̄` (for `w ≥ 1`). -/
theorem dev_eq_of_split {y d e : Fin w → ℝ} {p : ℝ} (hw : 0 < w) (h : ∀ k, y k + d k = p + e k)
    (k : Fin w) :
    y k - (∑ j, y j) / w = (e k - (∑ j, e j) / w) - (d k - (∑ j, d j) / w) := by
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hs : ∑ j, y j = w * p + ∑ j, e j - ∑ j, d j := by
    have : ∑ j, (y j + d j) = ∑ j, (p + e j) := sum_congr rfl fun j _ => h j
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hy : y k = p + e k - d k := by linarith [h k]
  rw [hs, hy]
  field_simp
  ring

/-- Squared deviations of `y` when `y + d = p + e` pointwise: at most `2 Σ (e − ē)² + 2 Σ (d − d̄)²`. -/
theorem split_var {y d e : Fin w → ℝ} {p : ℝ} (hw : 0 < w) (h : ∀ k, y k + d k = p + e k) :
    ∑ k, (y k - (∑ j, y j) / w) ^ 2 ≤
      2 * ∑ k, (e k - (∑ j, e j) / w) ^ 2 + 2 * ∑ k, (d k - (∑ j, d j) / w) ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [dev_eq_of_split hw h k]
  nlinarith [sq_nonneg ((e k - (∑ j, e j) / w) + (d k - (∑ j, d j) / w))]

theorem natAbs_sub_eq (a p : ℕ) : |(a : ℝ) - p| = ((a - p : ℕ) : ℝ) + ((p - a : ℕ) : ℝ) := by
  rcases le_total a p with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (a : ℝ) ≤ p := by exact_mod_cast h
      linarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (p : ℝ) ≤ a := by exact_mod_cast h
      linarith)]

/-- **The deviation mixer** (§7.3, special sources): for intervals `[0, ℓ_j)` of length at most
`2^t` and **any** reference length `p ≤ 2^t`, the counts after the row permutations satisfy
`Σ_k (y_k − ȳ)² ≤ 288 (t+1)^5 Σ_j |ℓ_j − p|`. -/
theorem deviation_mixer (hσ : Spectral σ) {s t : ℕ} (hts : t ≤ s) (ℓ : Fin w → ℕ) (p : ℕ)
    (hℓ : ∀ j, ℓ j ≤ 2 ^ t) (hp : p ≤ 2 ^ t) :
    ∑ k, ((mixCount (rowPerm σ s) (fun _ => 0) ℓ k : ℝ) - (∑ j, ℓ j : ℕ) / w) ^ 2 ≤
      288 * (t + 1) ^ 5 * ∑ j, |(ℓ j : ℝ) - p| := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  have hup := mixer σ hσ hts (fun _ => p) (fun j => ℓ j - p) (b := p) (Or.inl fun _ _ => rfl)
    (fun j => by have := hℓ j; show ℓ j - p ≤ 2 ^ t; omega)
  have hdn := mixer σ hσ hts ℓ (fun j => p - ℓ j) (b := p)
    (Or.inr fun j (hj : p - ℓ j ≠ 0) => by show ℓ j + (p - ℓ j) = p; omega)
    (fun j => by show p - ℓ j ≤ 2 ^ t; omega)
  have hs := split_var (w := w) (y := fun k => (mixCount (rowPerm σ s) (fun _ => 0) ℓ k : ℝ))
    (d := fun k => (mixCount (rowPerm σ s) ℓ (fun j => p - ℓ j) k : ℝ))
    (e := fun k => (mixCount (rowPerm σ s) (fun _ => p) (fun j => ℓ j - p) k : ℝ)) (p := p) hw
    (fun k => by exact_mod_cast mixCount_split_ref (rowPerm σ s) ℓ p k)
  simp only [← Nat.cast_sum, sum_mixCount] at hs
  refine hs.trans ?_
  calc 2 * ∑ k, ((mixCount (rowPerm σ s) (fun _ => p) (fun j => ℓ j - p) k : ℝ) -
          ((∑ j, (ℓ j - p) : ℕ) : ℝ) / w) ^ 2 +
        2 * ∑ k, ((mixCount (rowPerm σ s) ℓ (fun j => p - ℓ j) k : ℝ) -
          ((∑ j, (p - ℓ j) : ℕ) : ℝ) / w) ^ 2
      ≤ 2 * (144 * (t + 1) ^ 5 * ((∑ j, (ℓ j - p) : ℕ) : ℝ)) +
          2 * (144 * (t + 1) ^ 5 * ((∑ j, (p - ℓ j) : ℕ) : ℝ)) := by
        gcongr
    _ = 288 * (t + 1) ^ 5 * ∑ j, |(ℓ j : ℝ) - p| := by
        simp only [natAbs_sub_eq, sum_add_distrib, Nat.cast_sum]
        ring

/-- **Intervals with two moving endpoints**: for `[lo_j, hi_j)` with `lo_j ≤ hi_j ≤ 2^t` and
references `p, q ≤ 2^t`,
`Σ_k (y_k − ȳ)² ≤ 576 (t+1)^5 (Σ_j |hi_j − q| + Σ_j |lo_j − p|)`. -/
theorem interval_mixer (hσ : Spectral σ) {s t : ℕ} (hts : t ≤ s) (lo hi : Fin w → ℕ) (p q : ℕ)
    (hlh : ∀ j, lo j ≤ hi j) (hhi : ∀ j, hi j ≤ 2 ^ t) (hp : p ≤ 2 ^ t) (hq : q ≤ 2 ^ t) :
    ∑ k, ((mixCount (rowPerm σ s) lo (fun j => hi j - lo j) k : ℝ) -
        (∑ j, (hi j - lo j) : ℕ) / w) ^ 2 ≤
      576 * (t + 1) ^ 5 * (∑ j, |(hi j : ℝ) - q| + ∑ j, |(lo j : ℝ) - p|) := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  have hH := deviation_mixer σ hσ hts hi q hhi hq
  have hL := deviation_mixer σ hσ hts lo p (fun j => (hlh j).trans (hhi j)) hp
  have hsplit : ∀ k, (mixCount (rowPerm σ s) lo (fun j => hi j - lo j) k : ℝ) +
      (mixCount (rowPerm σ s) (fun _ => 0) lo k : ℝ) =
      0 + (mixCount (rowPerm σ s) (fun _ => 0) hi k : ℝ) := by
    intro k
    have e : (fun j => lo j + (hi j - lo j)) = hi := funext fun j => by have := hlh j; omega
    have h0 : mixCount (rowPerm σ s) (fun _ => 0) lo k +
        mixCount (rowPerm σ s) lo (fun j => hi j - lo j) k =
        mixCount (rowPerm σ s) (fun _ => 0) hi k := by
      have := mixCount_add (rowPerm σ s) (fun _ => 0) lo (fun j => hi j - lo j) k
      simp only [zero_add] at this
      rw [e] at this
      exact this
    have h0' : (mixCount (rowPerm σ s) (fun _ => 0) lo k : ℝ) +
        mixCount (rowPerm σ s) lo (fun j => hi j - lo j) k =
        mixCount (rowPerm σ s) (fun _ => 0) hi k := by exact_mod_cast h0
    linarith
  have hs := split_var (w := w)
    (y := fun k => (mixCount (rowPerm σ s) lo (fun j => hi j - lo j) k : ℝ))
    (d := fun k => (mixCount (rowPerm σ s) (fun _ => 0) lo k : ℝ))
    (e := fun k => (mixCount (rowPerm σ s) (fun _ => 0) hi k : ℝ)) (p := 0) hw hsplit
  simp only [← Nat.cast_sum, sum_mixCount] at hs
  refine hs.trans ?_
  calc 2 * ∑ k, ((mixCount (rowPerm σ s) (fun _ => 0) hi k : ℝ) - ((∑ j, hi j : ℕ) : ℝ) / w) ^ 2 +
        2 * ∑ k, ((mixCount (rowPerm σ s) (fun _ => 0) lo k : ℝ) - ((∑ j, lo j : ℕ) : ℝ) / w) ^ 2
      ≤ 2 * (288 * (t + 1) ^ 5 * ∑ j, |(hi j : ℝ) - q|) +
          2 * (288 * (t + 1) ^ 5 * ∑ j, |(lo j : ℝ) - p|) := by
        gcongr
    _ = _ := by ring

/-! ### Lanes -/

/-- Squared deviations from any constant: `Σ_b (x_b − C)² = Σ_b (x_b − x̄)² + N (x̄ − C)²`. -/
theorem sum_sq_sub_const {β : Type*} [Fintype β] (x : β → ℝ) (C : ℝ) :
    ∑ b, (x b - C) ^ 2 =
      ∑ b, (x b - (∑ b', x b') / Fintype.card β) ^ 2 +
        Fintype.card β * ((∑ b', x b') / Fintype.card β - C) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card β) with h | h
  · have : IsEmpty β := Fintype.card_eq_zero_iff.mp h
    simp
  · have hN : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    set m := (∑ b', x b') / Fintype.card β with hm
    have hsum : ∑ b, (x b - m) = 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm]
      field_simp
      ring
    calc ∑ b, (x b - C) ^ 2 = ∑ b, ((x b - m) ^ 2 + 2 * (m - C) * (x b - m) + (m - C) ^ 2) :=
          sum_congr rfl fun b _ => by ring
      _ = ∑ b, (x b - m) ^ 2 + 2 * (m - C) * ∑ b, (x b - m) +
            Fintype.card β * (m - C) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      _ = _ := by rw [hsum]; ring

/-- **Centering globally** (§7.3): over columns indexed by (baseline, lane), the squared deviations
from the global mean are the within-lane squared deviations plus `N_lane Σ_lanes (lane mean −
global mean)²`. -/
theorem lane_var_eq {β γ : Type*} [Fintype β] [Fintype γ] (y : β → γ → ℝ) :
    ∑ b, ∑ l, (y b l - (∑ b', ∑ l', y b' l') / (Fintype.card β * Fintype.card γ)) ^ 2 =
      ∑ l, ∑ b, (y b l - (∑ b', y b' l) / Fintype.card β) ^ 2 +
        Fintype.card β * ∑ l, ((∑ b', y b' l) / Fintype.card β -
          (∑ b', ∑ l', y b' l') / (Fintype.card β * Fintype.card γ)) ^ 2 := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => sum_sq_sub_const (fun b => y b l) _

/-- **The between-lane part**: if the lane totals `T_l` differ pairwise by at most `Δ`, then
`N Σ_l (T_l/N − mean)² ≤ #lanes · Δ² / N`, the mean being that of the `T_l / N`. -/
theorem lane_between_le {γ : Type*} [Fintype γ] (T : γ → ℝ) {N : ℝ} (hN : 0 < N) {Δ : ℝ}
    (h : ∀ l l', |T l - T l'| ≤ Δ) :
    N * ∑ l, (T l / N - (∑ l', T l') / (N * Fintype.card γ)) ^ 2 ≤
      Fintype.card γ * Δ ^ 2 / N := by
  rcases Nat.eq_zero_or_pos (Fintype.card γ) with hc | hc
  · have : IsEmpty γ := Fintype.card_eq_zero_iff.mp hc
    simp
  have hc' : (0 : ℝ) < Fintype.card γ := by exact_mod_cast hc
  have hΔ : 0 ≤ Δ := by
    obtain ⟨l⟩ : Nonempty γ := Fintype.card_pos_iff.mp hc
    exact (abs_nonneg _).trans (h l l)
  have hpt : ∀ l, |T l / N - (∑ l', T l') / (N * Fintype.card γ)| ≤ Δ / N := by
    intro l
    have e : T l / N - (∑ l', T l') / (N * Fintype.card γ) =
        (∑ l', (T l - T l')) / (N * Fintype.card γ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hN hc'), div_le_div_iff₀ (mul_pos hN hc') hN]
    calc |∑ l', (T l - T l')| * N ≤ (∑ l', |T l - T l'|) * N :=
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hN.le
      _ ≤ (∑ _l' : γ, Δ) * N := mul_le_mul_of_nonneg_right (sum_le_sum fun l' _ => h l l') hN.le
      _ = Δ * (N * Fintype.card γ) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  calc N * ∑ l, (T l / N - (∑ l', T l') / (N * Fintype.card γ)) ^ 2
      ≤ N * ∑ _l : γ, (Δ / N) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) hN.le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt l) 2
    _ = Fintype.card γ * Δ ^ 2 / N := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp

/-! ### The third moment of mixed deviations -/

/-- Bounded counts: if `0 ≤ y_k ≤ M`, then `Σ_k |y_k − ȳ|³ ≤ M Σ_k (y_k − ȳ)²`. -/
theorem cube_dev_le_of_bounded (y : Fin w → ℝ) {M : ℝ} (h0 : ∀ k, 0 ≤ y k) (hM : ∀ k, y k ≤ M) :
    ∑ k, |y k - (∑ j, y j) / w| ^ 3 ≤ M * ∑ k, (y k - (∑ j, y j) / w) ^ 2 := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hmean0 : 0 ≤ (∑ j, y j) / w := div_nonneg (sum_nonneg fun j _ => h0 j) hw'.le
  have hmeanM : (∑ j, y j) / w ≤ M := by
    rw [div_le_iff₀ hw']
    calc ∑ j, y j ≤ ∑ _j : Fin w, M := sum_le_sum fun j _ => hM j
      _ = M * w := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have := sum_abs_cube_le (s := univ) (fun k => y k - (∑ j, y j) / w) (B := M) fun k _ => by
    rw [abs_le]; constructor <;> linarith [h0 k, hM k]
  simpa using this

/-- **One group of deviations**: an anchored family inside a window of `2^{g+1}` rows whose nonzero
lengths are at least `2^g` (and at most `2^t`) has third moment at most `288 (t+1)^5 Σ_j len_j²`. -/
theorem group_cube_le (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (hlen : ∀ j, len j ≤ 2 ^ t) {g a : ℕ}
    (hg : ∀ j, len j ≠ 0 → 2 ^ g ≤ len j)
    (hwin : ∀ j, len j ≠ 0 → a ≤ lo j ∧ lo j + len j ≤ a + 2 ^ (g + 1)) :
    ∑ k, |(mixCount (rowPerm σ s) lo len k : ℝ) -
        (∑ j, (mixCount (rowPerm σ s) lo len j : ℝ)) / w| ^ 3 ≤
      288 * (t + 1) ^ 5 * ∑ j, (len j : ℝ) ^ 2 := by
  have hbd : ∀ k, (mixCount (rowPerm σ s) lo len k : ℝ) ≤ 2 ^ (g + 1) := fun k => by
    have := mixCount_le_window (rowPerm σ s) lo len hwin k
    exact_mod_cast this
  have h1 := cube_dev_le_of_bounded (fun k => (mixCount (rowPerm σ s) lo len k : ℝ))
    (fun k => Nat.cast_nonneg _) hbd
  have hmix := mixer σ hσ hts lo len hanc hlen
  have hsum : ((∑ j, len j : ℕ) : ℝ) = ∑ j, (mixCount (rowPerm σ s) lo len j : ℝ) := by
    rw [← Nat.cast_sum, sum_mixCount]
  rw [← hsum] at h1 ⊢
  have hlen2 : (2 : ℝ) ^ (g + 1) * ∑ j, (len j : ℝ) ≤ 2 * ∑ j, (len j : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : len j = 0
    · simp [hj]
    · have := hg j hj
      have h' : (2 : ℝ) ^ g ≤ len j := by exact_mod_cast this
      rw [pow_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) (len j)]
  have hp : (0 : ℝ) ≤ 2 ^ (g + 1) := by positivity
  calc ∑ k, |(mixCount (rowPerm σ s) lo len k : ℝ) - ((∑ j, len j : ℕ) : ℝ) / w| ^ 3
      ≤ 2 ^ (g + 1) * ∑ k, ((mixCount (rowPerm σ s) lo len k : ℝ) -
          ((∑ j, len j : ℕ) : ℝ) / w) ^ 2 := h1
    _ ≤ 2 ^ (g + 1) * (144 * (t + 1) ^ 5 * ((∑ j, len j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmix hp
    _ = 144 * (t + 1) ^ 5 * (2 ^ (g + 1) * ∑ j, (len j : ℝ)) := by push_cast; ring
    _ ≤ 144 * (t + 1) ^ 5 * (2 * ∑ j, (len j : ℝ) ^ 2) := by gcongr
    _ = 288 * (t + 1) ^ 5 * ∑ j, (len j : ℝ) ^ 2 := by ring

/-- Centering a sum of groups: if `y = c + Σ_g a_g − Σ_g b_g` pointwise, then
`y − ȳ = Σ_g (a_g − ā_g) − Σ_g (b_g − b̄_g)`. -/
theorem dev_sum_eq {γ : Type*} (G : Finset γ) {y : Fin w → ℝ} {a b : γ → Fin w → ℝ} {c : ℝ}
    (hw : 0 < w) (h : ∀ k, y k = c + ∑ g ∈ G, a g k - ∑ g ∈ G, b g k) (k : Fin w) :
    y k - (∑ j, y j) / w =
      ∑ g ∈ G, (a g k - (∑ j, a g j) / w) - ∑ g ∈ G, (b g k - (∑ j, b g j) / w) := by
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hs : ∑ j, y j = w * c + ∑ g ∈ G, ∑ j, a g j - ∑ g ∈ G, ∑ j, b g j := by
    rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_comm (s := univ) (t := G),
      sum_comm (s := univ) (t := G) (f := fun j g => b g j)]
  rw [hs, h k, sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div]
  field_simp
  ring

theorem cube_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb),
    sq_nonneg (a + b), mul_nonneg (sq_nonneg (a - b)) (add_nonneg ha hb)]

/-- The group of a deviation of length `x`: its dyadic length class `⌊log₂ x⌋`. -/
theorem log_lt_of_le_pow {x t : ℕ} (hx : x ≠ 0) (h : x ≤ 2 ^ t) : Nat.log 2 x < t + 1 :=
  Nat.log_lt_of_lt_pow hx (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self t)))

theorem sum_group_sq {γ : Type*} [DecidableEq γ] (G : Finset γ) (grp : Fin w → γ) (x : Fin w → ℕ)
    (hgrp : ∀ j, x j ≠ 0 → grp j ∈ G) :
    ∑ g ∈ G, ∑ j, ((if grp j = g then x j else 0 : ℕ) : ℝ) ^ 2 = ∑ j, (x j : ℝ) ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : x j = 0
  · simp [hj]
  · have : ∀ g ∈ G, ((if grp j = g then x j else 0 : ℕ) : ℝ) ^ 2 =
        if grp j = g then (x j : ℝ) ^ 2 else 0 := fun g _ => by split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, ite_eq_left_iff.mpr fun h => absurd (hgrp j hj) h]

/-- **The third moment of mixed deviations** (§7.5, Lemma "Third moment", core): for intervals
`[0, ℓ_j)` of length at most `2^t` and any reference length `p ≤ 2^t`, the counts after the row
permutations satisfy `Σ_k |y_k − ȳ|³ ≤ 1152 (t+1)^7 Σ_j (ℓ_j − p)²`. -/
theorem deviation_cube (hσ : Spectral σ) {s t : ℕ} (hts : t ≤ s) (ℓ : Fin w → ℕ) (p : ℕ)
    (hℓ : ∀ j, ℓ j ≤ 2 ^ t) (hp : p ≤ 2 ^ t) :
    ∑ k, |(mixCount (rowPerm σ s) (fun _ => 0) ℓ k : ℝ) - (∑ j, ℓ j : ℕ) / w| ^ 3 ≤
      1152 * (t + 1) ^ 7 * ∑ j, ((ℓ j : ℝ) - p) ^ 2 := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  set π := rowPerm σ s with hπ
  set G := range (t + 1) with hG
  -- the groups of deviations, by direction and dyadic length
  set upLen : ℕ → Fin w → ℕ := fun g j => if Nat.log 2 (ℓ j - p) = g then ℓ j - p else 0
    with hupLen
  set dnLen : ℕ → Fin w → ℕ := fun g j => if Nat.log 2 (p - ℓ j) = g then p - ℓ j else 0
    with hdnLen
  have hupG : ∀ j, ℓ j - p ≠ 0 → Nat.log 2 (ℓ j - p) ∈ G := fun j hj =>
    mem_range.mpr (log_lt_of_le_pow hj (by have := hℓ j; omega))
  have hdnG : ∀ j, p - ℓ j ≠ 0 → Nat.log 2 (p - ℓ j) ∈ G := fun j hj =>
    mem_range.mpr (log_lt_of_le_pow hj (by omega))
  have hUp : ∀ k, mixCount π (fun _ => p) (fun j => ℓ j - p) k =
      ∑ g ∈ G, mixCount π (fun _ => p) (upLen g) k := fun k =>
    mixCount_sum_groups π (fun _ => p) (fun j => ℓ j - p) G (fun j => Nat.log 2 (ℓ j - p)) hupG k
  have hDn : ∀ k, mixCount π ℓ (fun j => p - ℓ j) k = ∑ g ∈ G, mixCount π ℓ (dnLen g) k :=
    fun k => mixCount_sum_groups π ℓ (fun j => p - ℓ j) G (fun j => Nat.log 2 (p - ℓ j)) hdnG k
  -- the pointwise decomposition `y = p + Σ up − Σ down`
  have hy : ∀ k, (mixCount π (fun _ => 0) ℓ k : ℝ) =
      p + ∑ g ∈ G, (mixCount π (fun _ => p) (upLen g) k : ℝ) -
        ∑ g ∈ G, (mixCount π ℓ (dnLen g) k : ℝ) := by
    intro k
    have h := mixCount_split_ref π ℓ p k
    rw [hUp k, hDn k] at h
    have h' : (mixCount π (fun _ => 0) ℓ k : ℝ) + ∑ g ∈ G, (mixCount π ℓ (dnLen g) k : ℝ) =
        p + ∑ g ∈ G, (mixCount π (fun _ => p) (upLen g) k : ℝ) := by exact_mod_cast h
    linarith
  -- each group
  have hupc : ∀ g ∈ G, ∑ k, |(mixCount π (fun _ => p) (upLen g) k : ℝ) -
      (∑ j, (mixCount π (fun _ => p) (upLen g) j : ℝ)) / w| ^ 3 ≤
      288 * (t + 1) ^ 5 * ∑ j, (upLen g j : ℝ) ^ 2 := by
    intro g _
    refine group_cube_le σ hσ hts (fun _ => p) (upLen g) (b := p) (Or.inl fun _ _ => rfl)
      (fun j => ?_) (g := g) (a := p) (fun j hj => ?_) (fun j hj => ?_)
    · simp only [upLen]; split_ifs <;> have := hℓ j <;> omega
    · simp only [upLen] at hj ⊢
      split_ifs at hj ⊢ with h
      · rw [← h]; exact Nat.pow_log_le_self 2 hj
      · exact absurd rfl hj
    · simp only [upLen] at hj ⊢
      split_ifs at hj ⊢ with h
      · refine ⟨le_rfl, ?_⟩
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (ℓ j - p)
        rw [h] at this
        omega
      · exact absurd rfl hj
  have hdnc : ∀ g ∈ G, ∑ k, |(mixCount π ℓ (dnLen g) k : ℝ) -
      (∑ j, (mixCount π ℓ (dnLen g) j : ℝ)) / w| ^ 3 ≤
      288 * (t + 1) ^ 5 * ∑ j, (dnLen g j : ℝ) ^ 2 := by
    intro g _
    refine group_cube_le σ hσ hts ℓ (dnLen g) (b := p) (Or.inr fun j hj => ?_)
      (fun j => ?_) (g := g) (a := p - 2 ^ (g + 1)) (fun j hj => ?_) (fun j hj => ?_)
    · simp only [dnLen] at hj ⊢
      split_ifs at hj ⊢ with h
      · omega
      · exact absurd rfl hj
    · simp only [dnLen]; split_ifs <;> omega
    · simp only [dnLen] at hj ⊢
      split_ifs at hj ⊢ with h
      · rw [← h]; exact Nat.pow_log_le_self 2 hj
      · exact absurd rfl hj
    · simp only [dnLen] at hj ⊢
      split_ifs at hj ⊢ with h
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - ℓ j)
        rw [h] at this
        constructor <;> omega
      · exact absurd rfl hj
  -- assemble
  have hmean : ((∑ j, ℓ j : ℕ) : ℝ) = ∑ j, (mixCount π (fun _ => 0) ℓ j : ℝ) := by
    rw [← Nat.cast_sum, sum_mixCount]
  rw [hmean]
  set A := fun g k => (mixCount π (fun _ => p) (upLen g) k : ℝ) -
    (∑ j, (mixCount π (fun _ => p) (upLen g) j : ℝ)) / w with hA
  set B := fun g k => (mixCount π ℓ (dnLen g) k : ℝ) -
    (∑ j, (mixCount π ℓ (dnLen g) j : ℝ)) / w with hB
  have hdev : ∀ k, (mixCount π (fun _ => 0) ℓ k : ℝ) -
      (∑ j, (mixCount π (fun _ => 0) ℓ j : ℝ)) / w = ∑ g ∈ G, A g k - ∑ g ∈ G, B g k :=
    fun k => dev_sum_eq G hw hy k
  have hpt : ∀ k, |(mixCount π (fun _ => 0) ℓ k : ℝ) -
      (∑ j, (mixCount π (fun _ => 0) ℓ j : ℝ)) / w| ^ 3 ≤
      4 * (t + 1) ^ 2 * ∑ g ∈ G, (|A g k| ^ 3 + |B g k| ^ 3) := by
    intro k
    rw [hdev k]
    have h1 : |∑ g ∈ G, A g k - ∑ g ∈ G, B g k| ≤ ∑ g ∈ G, (|A g k| + |B g k|) := by
      rw [sum_add_distrib]
      exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    have h2 : (∑ g ∈ G, (|A g k| + |B g k|)) ^ 3 ≤
        (G.card : ℝ) ^ 2 * ∑ g ∈ G, (|A g k| + |B g k|) ^ 3 :=
      pow_sum_le_card_mul_sum_pow (fun g _ => by positivity) 2
    have h3 : ∑ g ∈ G, (|A g k| + |B g k|) ^ 3 ≤ ∑ g ∈ G, 4 * (|A g k| ^ 3 + |B g k| ^ 3) :=
      sum_le_sum fun g _ => cube_add_le (abs_nonneg _) (abs_nonneg _)
    have hcard : (G.card : ℝ) = t + 1 := by rw [hG, card_range]; push_cast; ring
    calc |∑ g ∈ G, A g k - ∑ g ∈ G, B g k| ^ 3 ≤ (∑ g ∈ G, (|A g k| + |B g k|)) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ ≤ (G.card : ℝ) ^ 2 * ∑ g ∈ G, (|A g k| + |B g k|) ^ 3 := h2
      _ ≤ (G.card : ℝ) ^ 2 * ∑ g ∈ G, 4 * (|A g k| ^ 3 + |B g k| ^ 3) := by gcongr
      _ = 4 * (t + 1) ^ 2 * ∑ g ∈ G, (|A g k| ^ 3 + |B g k| ^ 3) := by
          rw [hcard, ← mul_sum]; ring
  calc ∑ k, |(mixCount π (fun _ => 0) ℓ k : ℝ) - (∑ j, (mixCount π (fun _ => 0) ℓ j : ℝ)) / w| ^ 3
      ≤ ∑ k, 4 * (t + 1) ^ 2 * ∑ g ∈ G, (|A g k| ^ 3 + |B g k| ^ 3) := sum_le_sum fun k _ => hpt k
    _ = 4 * (t + 1) ^ 2 * ∑ g ∈ G, (∑ k, |A g k| ^ 3 + ∑ k, |B g k| ^ 3) := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun g _ => sum_add_distrib
    _ ≤ 4 * (t + 1) ^ 2 * ∑ g ∈ G, (288 * (t + 1) ^ 5 * ∑ j, (upLen g j : ℝ) ^ 2 +
          288 * (t + 1) ^ 5 * ∑ j, (dnLen g j : ℝ) ^ 2) := by
        gcongr with g hg
        · exact hupc g hg
        · exact hdnc g hg
    _ = 1152 * (t + 1) ^ 7 * (∑ g ∈ G, ∑ j, (upLen g j : ℝ) ^ 2 +
          ∑ g ∈ G, ∑ j, (dnLen g j : ℝ) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    _ = 1152 * (t + 1) ^ 7 * ∑ j, ((ℓ j : ℝ) - p) ^ 2 := by
        rw [hupLen, hdnLen, sum_group_sq G (fun j => Nat.log 2 (ℓ j - p)) (fun j => ℓ j - p) hupG,
          sum_group_sq G (fun j => Nat.log 2 (p - ℓ j)) (fun j => p - ℓ j) hdnG, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rcases le_total (ℓ j) p with h | h
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

/-! ### The arrivals of one lane -/

/-- **The mixer estimate for the arrivals of one lane** (§7.3): the columns of a lane receive `no`
ordinary bands (anchored families `(olo b, olen b)`, Lemma 6) and `ns` special bands (intervals
`[slo b, shi b)` around references `sp b`, `sq b`), all mixed by the row permutations with digit
count `s ≥ t` and lengths at most `2^t`. Their summed counts satisfy
`Σ_k (y_k − ȳ)² ≤ (no + ns) · 576 (t+1)^5 · (J + Dev)`, with `J` the marks of the ordinary bands
and `Dev = Σ_b Σ_j (|shi_b j − sq b| + |slo_b j − sp b|)` the endpoint deviations of the special
ones. The coefficient `(no + ns) · 576 (t+1)^5` multiplies `J + Dev`, with `Dev` the literal sum of
the special bands' endpoint deviations. For `Passes.Arrivals.var`, whose budget is
`κ (marks + dev)`, `Passes.special_dev_le` converts `Dev` into the previous pass's `dev`
(`≤ 6 n_b · dev` for `n_b` special bands), giving `κ = 2 (no + ns) · 576 (t+1)^5 · max(1, 6 n_b)`;
`lane_var_eq` and `lane_between_le` add the centering across lanes. -/
theorem arrivals_var_le (hσ : Spectral σ) {s t : ℕ} (hts : t ≤ s) {no ns : ℕ}
    (olo olen : Fin no → Fin w → ℕ) (ob : Fin no → ℕ) (hanc : ∀ b, Anchored (olo b) (olen b) (ob b))
    (holen : ∀ b j, olen b j ≤ 2 ^ t) (slo shi : Fin ns → Fin w → ℕ) (sp sq : Fin ns → ℕ)
    (hslh : ∀ b j, slo b j ≤ shi b j) (hshi : ∀ b j, shi b j ≤ 2 ^ t) (hsp : ∀ b, sp b ≤ 2 ^ t)
    (hsq : ∀ b, sq b ≤ 2 ^ t) :
    ∑ k, ((∑ b, (mixCount (rowPerm σ s) (olo b) (olen b) k : ℝ) +
        ∑ b, (mixCount (rowPerm σ s) (slo b) (fun j => shi b j - slo b j) k : ℝ)) -
      (∑ k', (∑ b, (mixCount (rowPerm σ s) (olo b) (olen b) k' : ℝ) +
        ∑ b, (mixCount (rowPerm σ s) (slo b) (fun j => shi b j - slo b j) k' : ℝ))) / w) ^ 2 ≤
      ((no + ns : ℕ) : ℝ) * (576 * (t + 1) ^ 5) *
        (∑ b, ∑ j, (olen b j : ℝ) +
          ∑ b, (∑ j, |(shi b j : ℝ) - sq b| + ∑ j, |(slo b j : ℝ) - sp b|)) := by
  -- all bands as one family indexed by `Fin no ⊕ Fin ns`
  set y : Fin no ⊕ Fin ns → Fin w → ℝ := fun b k => match b with
    | .inl b => (mixCount (rowPerm σ s) (olo b) (olen b) k : ℝ)
    | .inr b => (mixCount (rowPerm σ s) (slo b) (fun j => shi b j - slo b j) k : ℝ) with hy
  set c : Fin no ⊕ Fin ns → ℝ := fun b => match b with
    | .inl b => 144 * (t + 1) ^ 5 * ∑ j, (olen b j : ℝ)
    | .inr b => 576 * (t + 1) ^ 5 * (∑ j, |(shi b j : ℝ) - sq b| + ∑ j, |(slo b j : ℝ) - sp b|)
    with hc
  have hband : ∀ b, ∑ k, (y b k - (∑ k', y b k') / w) ^ 2 ≤ c b := by
    intro b
    rcases b with b | b
    · have h := mixer σ hσ hts (olo b) (olen b) (hanc b) (holen b)
      have hs : ((∑ j, olen b j : ℕ) : ℝ) = ∑ k', (mixCount (rowPerm σ s) (olo b) (olen b) k' : ℝ) := by
        rw [← Nat.cast_sum, sum_mixCount]
      simp only [hy, hc]
      rw [← hs]
      push_cast at h ⊢
      exact h
    · have h := interval_mixer σ hσ hts (slo b) (shi b) (sp b) (sq b) (hslh b) (hshi b) (hsp b) (hsq b)
      have hs : ((∑ j, (shi b j - slo b j) : ℕ) : ℝ) =
          ∑ k', (mixCount (rowPerm σ s) (slo b) (fun j => shi b j - slo b j) k' : ℝ) := by
        rw [← Nat.cast_sum, sum_mixCount]
      simp only [hy, hc]
      rw [← hs]
      exact h
  have hsum := sum_var_le (univ : Finset (Fin no ⊕ Fin ns)) y (fun b => (∑ k', y b k') / w)
  have hsplit : ∀ k, ∑ b, y b k = ∑ b, (mixCount (rowPerm σ s) (olo b) (olen b) k : ℝ) +
      ∑ b, (mixCount (rowPerm σ s) (slo b) (fun j => shi b j - slo b j) k : ℝ) := fun k => by
    rw [Fintype.sum_sum_type]
  have hmean : ∑ b, (∑ k', y b k') / w = (∑ k', (∑ b, (mixCount (rowPerm σ s) (olo b) (olen b) k' : ℝ) +
      ∑ b, (mixCount (rowPerm σ s) (slo b) (fun j => shi b j - slo b j) k' : ℝ))) / w := by
    rw [← sum_div, sum_comm]
    congr 1
    exact sum_congr rfl fun k _ => hsplit k
  rw [← hmean]
  simp only [← hsplit]
  refine hsum.trans ?_
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcb : ∑ b ∈ (univ : Finset (Fin no ⊕ Fin ns)), ∑ k, (y b k - (∑ k', y b k') / w) ^ 2 ≤
      ∑ b, c b := sum_le_sum fun b _ => hband b
  have hc_le : ∑ b, c b ≤ 576 * (t + 1) ^ 5 * (∑ b, ∑ j, (olen b j : ℝ) +
      ∑ b, (∑ j, |(shi b j : ℝ) - sq b| + ∑ j, |(slo b j : ℝ) - sp b|)) := by
    rw [Fintype.sum_sum_type]
    simp only [hc]
    rw [mul_add, ← mul_sum, ← mul_sum]
    have h0 : (0 : ℝ) ≤ ∑ b, ∑ j, (olen b j : ℝ) := by positivity
    have : 144 * ((t : ℝ) + 1) ^ 5 * ∑ b, ∑ j, (olen b j : ℝ) ≤
        576 * (t + 1) ^ 5 * ∑ b, ∑ j, (olen b j : ℝ) := by
      have : (0 : ℝ) ≤ (t + 1) ^ 5 * ∑ b, ∑ j, (olen b j : ℝ) := by positivity
      nlinarith
    linarith
  have hn : (0 : ℝ) ≤ ((no + ns : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((no + ns : ℕ) : ℝ) * ∑ b ∈ (univ : Finset (Fin no ⊕ Fin ns)),
        ∑ k, (y b k - (∑ k', y b k') / w) ^ 2
      ≤ ((no + ns : ℕ) : ℝ) * (576 * (t + 1) ^ 5 * (∑ b, ∑ j, (olen b j : ℝ) +
          ∑ b, (∑ j, |(shi b j : ℝ) - sq b| + ∑ j, |(slo b j : ℝ) - sp b|))) :=
        mul_le_mul_of_nonneg_left (hcb.trans hc_le) hn
    _ = _ := by ring

end Routing

end ExplicitMajority
