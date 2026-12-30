import ExplicitMajority.Mixer.Nonbacktracking
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-!
# From aligned blocks to marked intervals

Manuscript, §3.3, proof of Lemma 6, "From blocks to marked intervals". Column `j` carries marks in
the rows `[lo j, lo j + len j)`, and row `i` moves its entries by a permutation `π i` of the
columns. `mixCount π lo len k` counts the marks that arrive in column `k`; they total
`J = Σ_j len j` (`sum_mixCount`), so their mean is `J / w`.

The argument uses only an estimate for aligned blocks of rows: for `h ≤ t`, every block
`[a 2^h, (a+1) 2^h)` and every vector `f` of sum zero, the pushforward of `f` by the block sum has
squared norm at most `κ 2^h ‖f‖²`. Then (`interval_bound`): if every interval has length at most
`2^t`, and for each `g` the intervals with length in `[2^g, 2^{g+1})` lie in one window of `2^{g+1}`
rows, the centered counts satisfy `Σ_k (y_k − J/w)² ≤ 4κ (t+1)³ J`.

* Each interval is cut into aligned dyadic blocks by a two-sided greedy (`cutBlocks`): at scale
  `h`, the remaining rows are the blocks `[L, R)`; the block `L` is taken if `L` is odd and the
  block `R − 1` if `R` is odd, and the rest pairs up into blocks of scale `h + 1`. So at most two
  blocks per scale (`card_cutBlocks_le`), all inside the interval (`cutBlocks_bounds`), and they
  partition it (`sum_Ico_eq_cut`).
* A block of scale `h` inside a window of `2^{g+1}` rows is one of `2^{g+1−h}` candidates
  (`mem_window`). For each candidate `I` let `V_I` be the columns of the length class using it; the
  class contributes `Σ_I (block sum of I) applied to the centered indicator of V_I`, and
  `Σ_I |V_I| ≤ 2 N_g` (`N_g` intervals in the class).
* Cauchy–Schwarz with equal weights over the candidates, the scales `h ≤ g` and the classes
  `g ≤ t` (`sum_sq_sum_le`), and `Σ_g 2^g N_g ≤ J`, give the bound.
-/

namespace ExplicitMajority

namespace Mixer

open Finset

/-! ### The greedy cut of an interval into aligned dyadic blocks -/

/-- At one scale the remaining rows are the blocks `[L, R)`; the left end moves past block `L` when
`L` is odd (block `L` is taken). -/
def leftEnd (L R : ℕ) : ℕ := if L % 2 = 1 ∧ L < R then L + 1 else L

/-- The right end moves before block `R − 1` when `R` is odd (block `R − 1` is taken). -/
def rightEnd (L R : ℕ) : ℕ := if R % 2 = 1 ∧ leftEnd L R < R then R - 1 else R

/-- The blocks taken at one scale from `[L, R)`: `L` if it is odd, `R − 1` if `R` is odd. -/
def endBlocks (L R : ℕ) : Finset ℕ :=
  (if L % 2 = 1 ∧ L < R then {L} else ∅) ∪ (if R % 2 = 1 ∧ leftEnd L R < R then {R - 1} else ∅)

/-- The remaining blocks `[L_h, R_h)` of scale `h` when cutting the rows `[lo, hi)`. -/
def cutEnds (lo hi : ℕ) : ℕ → ℕ × ℕ
  | 0 => (lo, hi)
  | h + 1 =>
    let p := cutEnds lo hi h
    (leftEnd p.1 p.2 / 2, rightEnd p.1 p.2 / 2)

/-- **The greedy cut** of the rows `[lo, hi)`: the aligned blocks of scale `h` it uses, block `a`
being the rows `[a 2^h, (a+1) 2^h)`. -/
def cutBlocks (lo hi h : ℕ) : Finset ℕ := endBlocks (cutEnds lo hi h).1 (cutEnds lo hi h).2

theorem ends_le {L R : ℕ} (h : L ≤ R) :
    L ≤ leftEnd L R ∧ leftEnd L R ≤ rightEnd L R ∧ rightEnd L R ≤ R := by
  unfold rightEnd leftEnd; split_ifs <;> omega

theorem ends_even {L R : ℕ} (h : leftEnd L R < rightEnd L R) :
    leftEnd L R % 2 = 0 ∧ rightEnd L R % 2 = 0 := by
  unfold rightEnd leftEnd at *; split_ifs at * <;> omega

theorem half_mul_pow {L : ℕ} (hL : L % 2 = 0) (h : ℕ) : L / 2 * 2 ^ (h + 1) = L * 2 ^ h := by
  rw [pow_succ, mul_comm (2 ^ h) 2, ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hL)]

theorem sum_Ico_block {M : Type*} [AddCommMonoid M] (F : ℕ → M) (a h : ℕ) :
    ∑ i ∈ Ico (a * 2 ^ h) ((a + 1) * 2 ^ h), F i = ∑ b ∈ range (2 ^ h), F (a * 2 ^ h + b) := by
  rw [sum_Ico_eq_sum_range, add_mul, one_mul, Nat.add_sub_cancel_left]

/-- One scale of the cut: the rows `[L 2^h, R 2^h)` are the taken blocks plus the rows of the
remaining blocks of scale `h + 1`. -/
theorem sum_Ico_scale {M : Type*} [AddCommMonoid M] (F : ℕ → M) {L R : ℕ} (hLR : L ≤ R)
    (h : ℕ) :
    ∑ i ∈ Ico (L * 2 ^ h) (R * 2 ^ h), F i =
      ∑ a ∈ endBlocks L R, ∑ b ∈ range (2 ^ h), F (a * 2 ^ h + b) +
        ∑ i ∈ Ico (leftEnd L R / 2 * 2 ^ (h + 1)) (rightEnd L R / 2 * 2 ^ (h + 1)), F i := by
  obtain ⟨h1, h2, h3⟩ := ends_le hLR
  have hP := Nat.two_pow_pos h
  -- the middle part
  have hmid : ∑ i ∈ Ico (leftEnd L R / 2 * 2 ^ (h + 1)) (rightEnd L R / 2 * 2 ^ (h + 1)), F i =
      ∑ i ∈ Ico (leftEnd L R * 2 ^ h) (rightEnd L R * 2 ^ h), F i := by
    rcases h2.lt_or_eq with hlt | heq
    · obtain ⟨e1, e2⟩ := ends_even hlt
      rw [half_mul_pow e1, half_mul_pow e2]
    · rw [heq, Ico_self, Ico_self]
  -- the left part
  have hleft : ∑ i ∈ Ico (L * 2 ^ h) (leftEnd L R * 2 ^ h), F i =
      ∑ a ∈ (if L % 2 = 1 ∧ L < R then {L} else ∅), ∑ b ∈ range (2 ^ h), F (a * 2 ^ h + b) := by
    by_cases hc : L % 2 = 1 ∧ L < R
    · rw [ite_eq_left hc, sum_singleton, leftEnd, ite_eq_left hc, sum_Ico_block]
    · rw [ite_eq_right hc, sum_empty, leftEnd, ite_eq_right hc, Ico_self, sum_empty]
  -- the right part
  have hright : ∑ i ∈ Ico (rightEnd L R * 2 ^ h) (R * 2 ^ h), F i =
      ∑ a ∈ (if R % 2 = 1 ∧ leftEnd L R < R then {R - 1} else ∅),
        ∑ b ∈ range (2 ^ h), F (a * 2 ^ h + b) := by
    by_cases hc : R % 2 = 1 ∧ leftEnd L R < R
    · rw [ite_eq_left hc, sum_singleton, rightEnd, ite_eq_left hc, ← sum_Ico_block,
        Nat.sub_add_cancel (by omega : 1 ≤ R)]
    · rw [ite_eq_right hc, sum_empty, rightEnd, ite_eq_right hc, Ico_self, sum_empty]
  have hdisj : Disjoint (if L % 2 = 1 ∧ L < R then {L} else (∅ : Finset ℕ))
      (if R % 2 = 1 ∧ leftEnd L R < R then {R - 1} else ∅) := by
    unfold leftEnd
    split_ifs <;> simp only [disjoint_singleton_left, mem_singleton, disjoint_empty_left,
      disjoint_empty_right]
    all_goals omega
  rw [endBlocks, sum_union hdisj, ← hleft, ← hright, hmid,
    ← sum_Ico_consecutive F (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ (h2.trans h3)),
    ← sum_Ico_consecutive F (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h3)]
  abel

/-- The invariants of the cut: the remaining blocks form an interval no longer than the original,
and, when nonempty, lie inside it. -/
theorem cutEnds_inv {lo hi : ℕ} (hlh : lo ≤ hi) (h : ℕ) :
    (cutEnds lo hi h).1 ≤ (cutEnds lo hi h).2 ∧
      ((cutEnds lo hi h).2 - (cutEnds lo hi h).1) * 2 ^ h ≤ hi - lo ∧
      ((cutEnds lo hi h).1 < (cutEnds lo hi h).2 →
        lo ≤ (cutEnds lo hi h).1 * 2 ^ h ∧ (cutEnds lo hi h).2 * 2 ^ h ≤ hi) := by
  induction h with
  | zero => simp [cutEnds]; omega
  | succ h ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    set L := (cutEnds lo hi h).1
    set R := (cutEnds lo hi h).2
    obtain ⟨h1, h2, h3⟩ := ends_le i1
    have hc : cutEnds lo hi (h + 1) = (leftEnd L R / 2, rightEnd L R / 2) := rfl
    rw [hc]
    simp only
    refine ⟨Nat.div_le_div_right h2, ?_, ?_⟩
    · rcases h2.lt_or_eq with hlt | heq
      · obtain ⟨e1, e2⟩ := ends_even hlt
        rw [Nat.sub_mul, half_mul_pow e1, half_mul_pow e2, ← Nat.sub_mul]
        calc (rightEnd L R - leftEnd L R) * 2 ^ h ≤ (R - L) * 2 ^ h :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ hi - lo := i2
      · rw [heq, Nat.sub_self, zero_mul]; exact Nat.zero_le _
    · intro hlt
      have hlt' : leftEnd L R < rightEnd L R := by
        by_contra hn
        have : leftEnd L R = rightEnd L R := le_antisymm h2 (not_lt.mp hn)
        rw [this] at hlt; exact lt_irrefl _ hlt
      obtain ⟨e1, e2⟩ := ends_even hlt'
      obtain ⟨j1, j2⟩ := i3 (by omega)
      rw [half_mul_pow e1, half_mul_pow e2]
      exact ⟨j1.trans (Nat.mul_le_mul_right _ h1), (Nat.mul_le_mul_right _ h3).trans j2⟩

theorem sum_Ico_cut {M : Type*} [AddCommMonoid M] (F : ℕ → M) {lo hi : ℕ} (hlh : lo ≤ hi)
    (N : ℕ) :
    ∑ i ∈ Ico lo hi, F i =
      ∑ h ∈ range N, ∑ a ∈ cutBlocks lo hi h, ∑ b ∈ range (2 ^ h), F (a * 2 ^ h + b) +
        ∑ i ∈ Ico ((cutEnds lo hi N).1 * 2 ^ N) ((cutEnds lo hi N).2 * 2 ^ N), F i := by
  induction N with
  | zero => simp [cutEnds]
  | succ N ih =>
    rw [ih, sum_range_succ, sum_Ico_scale F (cutEnds_inv hlh N).1 N, add_assoc]
    rfl

/-- **The cut partitions the interval**: if `hi − lo < 2^N`, the rows `[lo, hi)` are the disjoint
union of the blocks of `cutBlocks` at the scales `h < N`. -/
theorem sum_Ico_eq_cut {M : Type*} [AddCommMonoid M] (F : ℕ → M) {lo hi N : ℕ} (hlh : lo ≤ hi)
    (hN : hi - lo < 2 ^ N) :
    ∑ i ∈ Ico lo hi, F i =
      ∑ h ∈ range N, ∑ a ∈ cutBlocks lo hi h, ∑ b ∈ range (2 ^ h), F (a * 2 ^ h + b) := by
  rw [sum_Ico_cut F hlh N]
  obtain ⟨i1, i2, -⟩ := cutEnds_inv hlh N
  have hz : (cutEnds lo hi N).2 - (cutEnds lo hi N).1 = 0 := by
    by_contra hne
    have : 2 ^ N ≤ ((cutEnds lo hi N).2 - (cutEnds lo hi N).1) * 2 ^ N :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  have he : (cutEnds lo hi N).2 = (cutEnds lo hi N).1 := by omega
  rw [he, Ico_self, sum_empty, add_zero]

/-- At most two blocks per scale. -/
theorem card_cutBlocks_le (lo hi h : ℕ) : (cutBlocks lo hi h).card ≤ 2 := by
  unfold cutBlocks endBlocks
  refine (card_union_le _ _).trans ?_
  split_ifs <;> simp

/-- Every block of the cut lies inside the interval. -/
theorem cutBlocks_bounds {lo hi h a : ℕ} (hlh : lo ≤ hi) (ha : a ∈ cutBlocks lo hi h) :
    lo ≤ a * 2 ^ h ∧ (a + 1) * 2 ^ h ≤ hi := by
  obtain ⟨i1, -, i3⟩ := cutEnds_inv hlh h
  unfold cutBlocks endBlocks at ha
  set L := (cutEnds lo hi h).1
  set R := (cutEnds lo hi h).2
  rw [mem_union] at ha
  rcases ha with ha | ha
  · split_ifs at ha with hc
    · rw [mem_singleton] at ha
      subst ha
      obtain ⟨j1, j2⟩ := i3 hc.2
      exact ⟨j1, (Nat.mul_le_mul_right _ hc.2).trans j2⟩
    · simp at ha
  · split_ifs at ha with hc
    · rw [mem_singleton] at ha
      subst ha
      have hLR : L < R := lt_of_le_of_lt (ends_le i1).1 hc.2
      obtain ⟨j1, j2⟩ := i3 hLR
      refine ⟨j1.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]; exact j2
    · simp at ha

/-- A block of scale `h ≤ g + 1` inside a window of `2^{g+1}` rows starting at `W₀` is one of the
`2^{g+1−h}` candidates `W₀ / 2^h + r`, `r < 2^{g+1−h}`. -/
theorem mem_window {lo hi W₀ g h a : ℕ} (hhg : h ≤ g + 1) (hW₀ : W₀ ≤ lo)
    (hhi : hi ≤ W₀ + 2 ^ (g + 1)) (ha : lo ≤ a * 2 ^ h ∧ (a + 1) * 2 ^ h ≤ hi) :
    a ∈ Ico (W₀ / 2 ^ h) (W₀ / 2 ^ h + 2 ^ (g + 1 - h)) := by
  have hP := Nat.two_pow_pos h
  rw [mem_Ico]
  constructor
  · exact Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
  · have h1 : (a + 1) * 2 ^ h ≤ W₀ + 2 ^ (g + 1 - h) * 2 ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hhg]; omega
    have h2 := (Nat.le_div_iff_mul_le hP).mpr h1
    rw [Nat.add_mul_div_right _ _ hP] at h2
    omega

/-! ### The interval estimate -/

variable {w : ℕ}

/-- The marks of column `j` are the rows `[lo j, lo j + len j)`; row `i` sends its entry in column
`j` to column `π i j`. `mixCount π lo len k` counts the marks arriving in column `k`. -/
def mixCount (π : ℕ → Equiv.Perm (Fin w)) (lo len : Fin w → ℕ) (k : Fin w) : ℕ :=
  ∑ j, ((Ico (lo j) (lo j + len j)).filter fun i => π i j = k).card

/-- Every mark arrives in exactly one column: the counts total `J = Σ_j len j`. -/
theorem sum_mixCount (π : ℕ → Equiv.Perm (Fin w)) (lo len : Fin w → ℕ) :
    ∑ k, mixCount π lo len k = ∑ j, len j := by
  unfold mixCount
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_eq_sum_card_fiberwise (fun i _ => mem_univ (π i j)), Nat.card_Ico,
    Nat.add_sub_cancel_left]

/-- Cauchy–Schwarz with equal weights: `‖Σ_{i∈s} u_i‖² ≤ |s| Σ_{i∈s} ‖u_i‖²`. -/
theorem sum_sq_sum_le {ι κ : Type*} [Fintype κ] (s : Finset ι) (u : ι → κ → ℝ) :
    ∑ k, (∑ i ∈ s, u i k) ^ 2 ≤ s.card * ∑ i ∈ s, ∑ k, u i k ^ 2 := by
  calc ∑ k, (∑ i ∈ s, u i k) ^ 2 ≤ ∑ k, (s.card : ℝ) * ∑ i ∈ s, u i k ^ 2 :=
        sum_le_sum fun k _ => sq_sum_le_card_mul_sum_sq
    _ = s.card * ∑ i ∈ s, ∑ k, u i k ^ 2 := by rw [← mul_sum, sum_comm]

/-- The block sum of an aligned block applied to the centered indicator of a set `V` of columns:
squared norm at most `κ 2^h |V|`. -/
theorem block_indicator_bound (π : ℕ → Equiv.Perm (Fin w)) {κ : ℝ} (hκ : 0 ≤ κ) {h : ℕ}
    (a : ℕ)
    (hb : ∀ f : Fin w → ℝ, ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ h), f ((π (a * 2 ^ h + b)).symm k)) ^ 2 ≤
        κ * 2 ^ h * ∑ k, f k ^ 2)
    (V : Finset (Fin w)) :
    ∑ k, (∑ j ∈ V, ∑ b ∈ range (2 ^ h),
      ((if (π (a * 2 ^ h + b)).symm k = j then 1 else 0) - 1 / (w : ℝ))) ^ 2 ≤
        κ * 2 ^ h * V.card := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    simp only [univ_eq_empty, sum_empty]
    have : V = ∅ := Finset.eq_empty_of_forall_notMem fun j => j.elim0
    subst this
    simp
  have hw' : (w : ℝ) ≠ 0 := by positivity
  set f : Fin w → ℝ := fun x => (if x ∈ V then 1 else 0) - V.card / (w : ℝ) with hf
  have hrw : ∀ k, (∑ j ∈ V, ∑ b ∈ range (2 ^ h),
      ((if (π (a * 2 ^ h + b)).symm k = j then 1 else 0) - 1 / (w : ℝ))) =
      ∑ b ∈ range (2 ^ h), f ((π (a * 2 ^ h + b)).symm k) := by
    intro k
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, mul_one_div]
  simp only [hrw]
  have hf0 : ∑ k, f k = 0 := by
    rw [hf, sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, univ_inter]
    field_simp
    ring
  refine (hb f hf0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- `‖1_V − |V|/w‖² = |V| − |V|²/w ≤ |V|`
  have hm0 : 0 ≤ (V.card : ℝ) / w := by positivity
  have hexp : ∑ k, f k ^ 2 = V.card - V.card * (V.card / (w : ℝ)) := by
    have : ∀ k, f k ^ 2 = (if k ∈ V then 1 else 0) - 2 * (V.card / (w : ℝ)) *
        (if k ∈ V then 1 else 0) + (V.card / (w : ℝ)) ^ 2 := by
      intro k; by_cases hk : k ∈ V <;> simp only [hf, hk, ↓reduceIte] <;> ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.filter_mem_eq_inter, univ_inter]
    field_simp
    ring
  rw [hexp]
  nlinarith [mul_nonneg (Nat.cast_nonneg V.card) hm0]

/-- **The interval estimate.** If the aligned block sums of the row permutations satisfy the
squared bound `κ 2^h` for `h ≤ t`, every interval has length at most `2^t`, and for each `g` the
intervals with length in `[2^g, 2^{g+1})` lie in one window of `2^{g+1}` rows, then the counts
`y_k = mixCount π lo len k`, with total `J`, satisfy `Σ_k (y_k − J/w)² ≤ 4κ (t+1)³ J`. -/
theorem interval_bound (π : ℕ → Equiv.Perm (Fin w)) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℕ)
    (hblock : ∀ h ≤ t, ∀ (a : ℕ) (f : Fin w → ℝ), ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ h), f ((π (a * 2 ^ h + b)).symm k)) ^ 2 ≤
        κ * 2 ^ h * ∑ k, f k ^ 2)
    (lo len : Fin w → ℕ) (hlen : ∀ j, len j ≤ 2 ^ t)
    (hwin : ∀ g, ∃ W₀, ∀ j, 2 ^ g ≤ len j → len j < 2 ^ (g + 1) →
      W₀ ≤ lo j ∧ lo j + len j ≤ W₀ + 2 ^ (g + 1)) :
    ∑ k, ((mixCount π lo len k : ℝ) - (∑ j, len j : ℕ) / w) ^ 2 ≤
      4 * κ * (t + 1) ^ 3 * (∑ j, len j : ℕ) := by
  choose W hW using hwin
  -- the length classes
  set S : Finset (Fin w) := univ.filter fun j => len j ≠ 0 with hS
  set G : ℕ → Finset (Fin w) := fun g => S.filter fun j => Nat.log 2 (len j) = g with hG
  have hGlen : ∀ g j, j ∈ G g → 2 ^ g ≤ len j ∧ len j < 2 ^ (g + 1) := by
    intro g j hj
    simp only [hG, hS, mem_filter, mem_univ, true_and] at hj
    obtain ⟨hj0, rfl⟩ := hj
    exact ⟨Nat.pow_log_le_self 2 hj0, Nat.lt_pow_succ_log_self (by norm_num) _⟩
  set cb : Fin w → ℕ → Finset ℕ := fun j h => cutBlocks (lo j) (lo j + len j) h with hcb
  set Win : ℕ → ℕ → Finset ℕ := fun g h => Ico (W g / 2 ^ h) (W g / 2 ^ h + 2 ^ (g + 1 - h))
    with hWin
  set V : ℕ → ℕ → ℕ → Finset (Fin w) := fun g h a => (G g).filter fun j => a ∈ cb j h with hV
  set u : ℕ → ℕ → Fin w → Fin w → ℝ := fun h a j k => ∑ b ∈ range (2 ^ h),
    ((if (π (a * 2 ^ h + b)).symm k = j then 1 else 0) - 1 / (w : ℝ)) with hu
  set X : ℕ → ℕ → ℕ → Fin w → ℝ := fun g h a k => ∑ j ∈ V g h a, u h a j k with hX
  -- the decomposition of the centered counts
  have hdec : ∀ k, (mixCount π lo len k : ℝ) - (∑ j, len j : ℕ) / w =
      ∑ g ∈ range (t + 1), ∑ h ∈ range (g + 1), ∑ a ∈ Win g h, X g h a k := by
    intro k
    -- column by column
    have hcol : (mixCount π lo len k : ℝ) - (∑ j, len j : ℕ) / w =
        ∑ j, ∑ i ∈ Ico (lo j) (lo j + len j),
          ((if (π i).symm k = j then 1 else 0) - 1 / (w : ℝ)) := by
      simp only [mixCount, Nat.cast_sum, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
        sum_boole]
      congr 2
      · congr 1
        ext i
        simp only [mem_filter]
        exact and_congr_right fun _ => eq_comm.trans (Equiv.symm_apply_eq _).symm
      · ring
    rw [hcol]
    -- drop the empty columns and group the rest by length class
    rw [← sum_filter_of_ne (p := fun j => len j ≠ 0) (fun j _ hne => by
      intro h0; apply hne; rw [h0, Nat.add_zero, Ico_self, sum_empty])]
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range (t + 1))
      (g := fun j => Nat.log 2 (len j)) (fun j _ => mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.log_mono_right (hlen j)).trans (Nat.log_pow (by norm_num) t).le)))]
    refine sum_congr rfl fun g hg => ?_
    -- cut each interval of the class into blocks of scales `h ≤ g`
    have hcut : ∀ j ∈ G g, ∑ i ∈ Ico (lo j) (lo j + len j),
        ((if (π i).symm k = j then 1 else 0) - 1 / (w : ℝ)) =
        ∑ h ∈ range (g + 1), ∑ a ∈ cb j h, u h a j k := by
      intro j hj
      have hlt : lo j + len j - lo j < 2 ^ (g + 1) := by
        rw [Nat.add_sub_cancel_left]; exact (hGlen g j hj).2
      rw [sum_Ico_eq_cut _ (Nat.le_add_right _ _) hlt]
    rw [sum_congr rfl hcut, sum_comm]
    refine sum_congr rfl fun h hh => ?_
    -- collect the columns of the class by the candidate block they use
    refine sum_comm' fun j a => ?_
    simp only [hV, mem_filter]
    constructor
    · rintro ⟨hj, ha⟩
      refine ⟨⟨hj, ha⟩, ?_⟩
      have hb := cutBlocks_bounds (Nat.le_add_right _ _) ha
      exact mem_window (by have := mem_range.mp hh; omega) (hW g j (hGlen g j hj).1
        (hGlen g j hj).2).1 (hW g j (hGlen g j hj).1 (hGlen g j hj).2).2 hb
    · rintro ⟨⟨hj, ha⟩, -⟩; exact ⟨hj, ha⟩
  simp only [hdec]
  -- the norm of one candidate block
  have hXb : ∀ g ∈ range (t + 1), ∀ h ∈ range (g + 1), ∀ a,
      ∑ k, X g h a k ^ 2 ≤ κ * 2 ^ h * (V g h a).card := by
    intro g hg h hh a
    have hht : h ≤ t := by
      have := mem_range.mp hg; have := mem_range.mp hh; omega
    exact block_indicator_bound π hκ a (hblock h hht a) (V g h a)
  -- the columns of a class use at most two candidates per scale
  have hVsum : ∀ g h, ∑ a ∈ Win g h, ((V g h a).card : ℝ) ≤ 2 * (G g).card := by
    intro g h
    have hnat : ∑ a ∈ Win g h, (V g h a).card ≤ 2 * (G g).card := by
      simp only [hV, card_filter]
      rw [sum_comm]
      calc ∑ j ∈ G g, ∑ a ∈ Win g h, (if a ∈ cb j h then 1 else 0)
          ≤ ∑ j ∈ G g, 2 := by
            refine sum_le_sum fun j _ => ?_
            rw [← card_filter]
            exact (card_le_card fun a ha => (mem_filter.mp ha).2).trans
              (card_cutBlocks_le _ _ _)
        _ = 2 * (G g).card := by rw [sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  -- one scale of one class
  have hscale : ∀ g ∈ range (t + 1), ∀ h ∈ range (g + 1),
      ∑ k, (∑ a ∈ Win g h, X g h a k) ^ 2 ≤ 4 * κ * 2 ^ g * (G g).card := by
    intro g hg h hh
    have hhg : h ≤ g := Nat.lt_succ_iff.mp (mem_range.mp hh)
    refine (sum_sq_sum_le _ _).trans ?_
    have hcard : ((Win g h).card : ℝ) = 2 ^ (g + 1 - h) := by
      simp only [hWin, Nat.card_Ico, Nat.add_sub_cancel_left]; push_cast; ring
    calc ((Win g h).card : ℝ) * ∑ a ∈ Win g h, ∑ k, X g h a k ^ 2
        ≤ 2 ^ (g + 1 - h) * ∑ a ∈ Win g h, κ * 2 ^ h * ((V g h a).card : ℝ) := by
          rw [hcard]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hXb g hg h hh a)
            (by positivity)
      _ = κ * (2 ^ (g + 1 - h) * 2 ^ h) * ∑ a ∈ Win g h, ((V g h a).card : ℝ) := by
          rw [← mul_sum]; ring
      _ = κ * 2 ^ (g + 1) * ∑ a ∈ Win g h, ((V g h a).card : ℝ) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : h ≤ g + 1)]
      _ ≤ κ * 2 ^ (g + 1) * (2 * (G g).card) :=
          mul_le_mul_of_nonneg_left (hVsum g h) (by positivity)
      _ = 4 * κ * 2 ^ g * (G g).card := by rw [pow_succ]; ring
  -- one class
  have hclass : ∀ g ∈ range (t + 1),
      ∑ k, (∑ h ∈ range (g + 1), ∑ a ∈ Win g h, X g h a k) ^ 2 ≤
        (t + 1) ^ 2 * (4 * κ * 2 ^ g * (G g).card) := by
    intro g hg
    have hgt : (g : ℝ) + 1 ≤ t + 1 := by
      have := mem_range.mp hg
      exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp this)
    have hnn : 0 ≤ 4 * κ * 2 ^ g * ((G g).card : ℝ) := by positivity
    refine (sum_sq_sum_le _ _).trans ?_
    calc ((range (g + 1)).card : ℝ) *
          ∑ h ∈ range (g + 1), ∑ k, (∑ a ∈ Win g h, X g h a k) ^ 2
        ≤ ((g : ℝ) + 1) * ∑ h ∈ range (g + 1), 4 * κ * 2 ^ g * ((G g).card : ℝ) := by
          rw [card_range]; push_cast
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => hscale g hg h hh)
            (by positivity)
      _ = ((g : ℝ) + 1) ^ 2 * (4 * κ * 2 ^ g * (G g).card) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (t + 1) ^ 2 * (4 * κ * 2 ^ g * (G g).card) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hgt 2) hnn
  -- the classes together
  have hJ : ∑ g ∈ range (t + 1), (2 : ℝ) ^ g * (G g).card ≤ (∑ j, len j : ℕ) := by
    have hnat : ∑ g ∈ range (t + 1), 2 ^ g * (G g).card ≤ ∑ j, len j := by
      calc ∑ g ∈ range (t + 1), 2 ^ g * (G g).card
          = ∑ g ∈ range (t + 1), ∑ j ∈ G g, 2 ^ g := by
            refine sum_congr rfl fun g _ => ?_; rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ g ∈ range (t + 1), ∑ j ∈ G g, len j :=
            sum_le_sum fun g _ => sum_le_sum fun j hj => (hGlen g j hj).1
        _ = ∑ j ∈ S, len j := sum_fiberwise_of_maps_to (fun j _ => mem_range.mpr
            (Nat.lt_succ_of_le ((Nat.log_mono_right (hlen j)).trans
              (Nat.log_pow (by norm_num) t).le))) _
        _ ≤ ∑ j, len j := sum_le_sum_of_subset (subset_univ _)
    exact_mod_cast hnat
  refine (sum_sq_sum_le _ _).trans ?_
  calc ((range (t + 1)).card : ℝ) * ∑ g ∈ range (t + 1),
        ∑ k, (∑ h ∈ range (g + 1), ∑ a ∈ Win g h, X g h a k) ^ 2
      ≤ ((t : ℝ) + 1) * ∑ g ∈ range (t + 1), (t + 1) ^ 2 * (4 * κ * 2 ^ g * (G g).card) := by
        rw [card_range]; push_cast
        exact mul_le_mul_of_nonneg_left (sum_le_sum hclass) (by positivity)
    _ = 4 * κ * (t + 1) ^ 3 * ∑ g ∈ range (t + 1), (2 : ℝ) ^ g * (G g).card := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun g _ => ?_
        ring
    _ ≤ 4 * κ * (t + 1) ^ 3 * (∑ j, len j : ℕ) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)

end Mixer

end ExplicitMajority
