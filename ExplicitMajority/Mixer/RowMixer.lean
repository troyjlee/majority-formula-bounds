import ExplicitMajority.Mixer.Block
import ExplicitMajority.Mixer.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The row mixer (Lemma 6)

Manuscript, §3.3, Lemma 6 (Row mixer): "For a band of height `p` on `w'` columns there is one
permutation of the columns per row, constructible in time polynomial in `w'` and `p`, with the
following property. Suppose the marks are anchored: each column's marked positions form an
interval starting at the same endpoint, with all intervals extending in the same direction; the
common endpoint may be interior to the band. If there are `J` marks altogether, the vector `y` of
column counts after permutation has centered Euclidean norm `‖y − ȳ1‖₂ = O((log(2p))^{5/2} √J)`,
with a constant independent of `w'`. The same holds for the inverse permutations. Moreover, if the
rows are partitioned into aligned dyadic blocks of equal size, the bound holds within each block
with `J` replaced by the marks of that block, so the squared norms add up."

The permutations are `rowPerm σ s i`, built from three permutations `σ` satisfying the graph
provider's guarantee `Spectral σ` (the theorems are conditional on it). Column `j` is marked in the
rows `[lo j, lo j + len j)`; `Anchored lo len b` says that every nonempty interval starts at `b`,
or every nonempty one ends at `b`. `mixCount` counts the marks arriving in each column; their
mean is `J / w` with `J = Σ_j len j` (`sum_mixCount`).

* `mixer`: for `t ≤ s` and lengths at most `2^t`, `Σ_k (y_k − J/w)² ≤ 144 (t+1)^5 J`. A band of
  height `p` has `s = ⌈log₂ p⌉` digits and lengths at most `p ≤ 2^s` (`mixer_band`).
* `mixer_inv`: the same for the inverse permutations.
* `mixer_node`, `mixer_nodes` (and `mixer_node_inv`, `mixer_nodes_inv`): within each aligned
  node of `2^t` rows the bound holds with the node's marks (and `t` in place of `s`); summed over
  nodes it is at most `144 (t+1)^5 J`. No length bound is needed: inside a node the marks are
  anchored intervals of length at most `2^t` (`node_bound`).
* `mixer_log`: the manuscript's form, `Σ_k (y_k − J/w)² ≤ C log(2p)^5 J` with an absolute `C`.
-/

namespace ExplicitMajority

namespace Mixer

open Finset

variable {w : ℕ} (σ : Fin 3 → Equiv.Perm (Fin w))

/-- **Anchored marks.** Column `j` is marked in the rows `[lo j, lo j + len j)`; every nonempty
interval starts at the common endpoint `b`, or every nonempty interval ends at `b`. -/
def Anchored (lo len : Fin w → ℕ) (b : ℕ) : Prop :=
  (∀ j, len j ≠ 0 → lo j = b) ∨ ∀ j, len j ≠ 0 → lo j + len j = b

/-- Anchored intervals with lengths in `[2^g, 2^{g+1})` lie in one window of `2^{g+1}` rows. -/
theorem Anchored.window {lo len : Fin w → ℕ} {b : ℕ} (h : Anchored lo len b) (g : ℕ) :
    ∃ W₀, ∀ j, 2 ^ g ≤ len j → len j < 2 ^ (g + 1) →
      W₀ ≤ lo j ∧ lo j + len j ≤ W₀ + 2 ^ (g + 1) := by
  have hpos := Nat.two_pow_pos g
  rcases h with h | h
  · refine ⟨b, fun j hj1 hj2 => ?_⟩
    have := h j (by omega)
    omega
  · refine ⟨b - 2 ^ (g + 1), fun j hj1 hj2 => ?_⟩
    have := h j (by omega)
    omega

/-- The aligned-block bound for `h ≤ t ≤ s` in the form `κ 2^h` with `κ = 36 (t+1)²`. -/
theorem rowPerm_block (hσ : Spectral σ) {s t : ℕ} (hts : t ≤ s) :
    ∀ h ≤ t, ∀ (a : ℕ) (f : Fin w → ℝ), ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ h), f ((rowPerm σ s (a * 2 ^ h + b)).symm k)) ^ 2 ≤
        36 * ((t : ℝ) + 1) ^ 2 * 2 ^ h * ∑ k, f k ^ 2 := by
  intro h hh a f hf
  refine (walk_block σ hσ (hh.trans hts) a f hf).trans ?_
  have h1 : ((h : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hh) 2
  have h2 : (0 : ℝ) ≤ 2 ^ h * ∑ k, f k ^ 2 := mul_nonneg (by positivity) (sum_sq_nonneg f)
  nlinarith

/-- The same for the inverse row permutations. -/
theorem rowPerm_block_inv (hσ : Spectral σ) {s t : ℕ} (hts : t ≤ s) :
    ∀ h ≤ t, ∀ (a : ℕ) (f : Fin w → ℝ), ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ h), f ((rowPerm σ s (a * 2 ^ h + b)).symm.symm k)) ^ 2 ≤
        36 * ((t : ℝ) + 1) ^ 2 * 2 ^ h * ∑ k, f k ^ 2 := by
  intro h hh a f hf
  simp only [Equiv.symm_symm]
  refine (walk_block_inv σ hσ (hh.trans hts) a f hf).trans ?_
  have h1 : ((h : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hh) 2
  have h2 : (0 : ℝ) ≤ 2 ^ h * ∑ k, f k ^ 2 := mul_nonneg (by positivity) (sum_sq_nonneg f)
  nlinarith

/-- **The row mixer** (Lemma 6). For anchored marks with lengths at most `2^t`, `t ≤ s`, the
counts `y_k` of the marks that the row permutations send to column `k` satisfy
`Σ_k (y_k − J/w)² ≤ 144 (t+1)^5 J`, `J = Σ_j len j`, for every number of columns `w`. -/
theorem mixer (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (hlen : ∀ j, len j ≤ 2 ^ t) :
    ∑ k, ((mixCount (rowPerm σ s) lo len k : ℝ) - (∑ j, len j : ℕ) / w) ^ 2 ≤
      144 * (t + 1) ^ 5 * (∑ j, len j : ℕ) := by
  refine (interval_bound (rowPerm σ s) (κ := 36 * ((t : ℝ) + 1) ^ 2) (by positivity) t
    (rowPerm_block σ hσ hts) lo len hlen hanc.window).trans (le_of_eq ?_)
  ring

/-- **The row mixer for the inverse permutations.** -/
theorem mixer_inv (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (hlen : ∀ j, len j ≤ 2 ^ t) :
    ∑ k, ((mixCount (fun i => (rowPerm σ s i).symm) lo len k : ℝ) - (∑ j, len j : ℕ) / w) ^ 2 ≤
      144 * (t + 1) ^ 5 * (∑ j, len j : ℕ) := by
  refine (interval_bound (fun i => (rowPerm σ s i).symm) (κ := 36 * ((t : ℝ) + 1) ^ 2)
    (by positivity) t (rowPerm_block_inv σ hσ hts) lo len hlen hanc.window).trans (le_of_eq ?_)
  ring

/-- A band of height `p`: rows written with `⌈log₂ p⌉` digits, marks inside `[0, p)`. -/
theorem mixer_band (hσ : Spectral σ) {p b : ℕ} (lo len : Fin w → ℕ) (hanc : Anchored lo len b)
    (hp : ∀ j, lo j + len j ≤ p) :
    ∑ k, ((mixCount (rowPerm σ (Nat.clog 2 p)) lo len k : ℝ) - (∑ j, len j : ℕ) / w) ^ 2 ≤
      144 * (Nat.clog 2 p + 1) ^ 5 * (∑ j, len j : ℕ) :=
  mixer σ hσ le_rfl lo len hanc fun j => by
    have := Nat.le_pow_clog one_lt_two p
    have := hp j
    omega

/-! ### Aligned nodes -/

/-- The marks in node `a` of height `t` (the rows `[a 2^t, (a+1) 2^t)`), counted at the column
where the row permutations `π` send them. -/
def nodeCount (π : ℕ → Equiv.Perm (Fin w)) (lo len : Fin w → ℕ) (t a : ℕ) (k : Fin w) : ℕ :=
  ∑ j, ((Ico (lo j) (lo j + len j)).filter fun i => i / 2 ^ t = a ∧ π i j = k).card

/-- The number of marks in node `a` of height `t`. -/
def nodeMarks (lo len : Fin w → ℕ) (t a : ℕ) : ℕ :=
  ∑ j, ((Ico (lo j) (lo j + len j)).filter fun i => i / 2 ^ t = a).card

theorem filter_node (l n t a : ℕ) :
    (Ico l (l + n)).filter (fun i => i / 2 ^ t = a) =
      Ico (max l (a * 2 ^ t)) (max l (a * 2 ^ t) +
        (min (l + n) ((a + 1) * 2 ^ t) - max l (a * 2 ^ t))) := by
  have hP := Nat.two_pow_pos t
  ext i
  simp only [mem_filter, mem_Ico]
  have hdiv : i / 2 ^ t = a ↔ a * 2 ^ t ≤ i ∧ i < (a + 1) * 2 ^ t := by
    constructor
    · rintro rfl
      refine ⟨Nat.div_mul_le_self i _, ?_⟩
      have := Nat.lt_div_mul_add (a := i) hP
      rw [add_mul, one_mul]; exact this
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv]
  omega

/-- The bound within one aligned node of `2^t` rows, for any row permutations whose aligned block
sums satisfy the squared bound `κ 2^h` for `h ≤ t`: the node's marks are again anchored intervals,
of length at most `2^t`. -/
theorem node_bound (π : ℕ → Equiv.Perm (Fin w)) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℕ)
    (hblock : ∀ h ≤ t, ∀ (a : ℕ) (f : Fin w → ℝ), ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ h), f ((π (a * 2 ^ h + b)).symm k)) ^ 2 ≤
        κ * 2 ^ h * ∑ k, f k ^ 2)
    (lo len : Fin w → ℕ) {b : ℕ} (hanc : Anchored lo len b) (a : ℕ) :
    ∑ k, ((nodeCount π lo len t a k : ℝ) - nodeMarks lo len t a / w) ^ 2 ≤
      4 * κ * (t + 1) ^ 3 * nodeMarks lo len t a := by
  set lo' : Fin w → ℕ := fun j => max (lo j) (a * 2 ^ t) with hlo'
  set len' : Fin w → ℕ := fun j => min (lo j + len j) ((a + 1) * 2 ^ t) - lo' j with hlen'
  have hcount : ∀ k, nodeCount π lo len t a k = mixCount π lo' len' k := by
    intro k
    unfold nodeCount mixCount
    refine sum_congr rfl fun j _ => ?_
    rw [← filter_node, filter_filter]
  have hmarks : nodeMarks lo len t a = ∑ j, len' j := by
    unfold nodeMarks
    refine sum_congr rfl fun j _ => ?_
    rw [filter_node, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hanc' : Anchored lo' len' (max b (a * 2 ^ t)) ∨
      Anchored lo' len' (min b ((a + 1) * 2 ^ t)) := by
    rcases hanc with h | h
    · left; left
      intro j hj
      have : len j ≠ 0 := by intro h0; apply hj; simp only [hlen', hlo', h0]; omega
      simp only [hlo', h j this]
    · right; right
      intro j hj
      have : len j ≠ 0 := by intro h0; apply hj; simp only [hlen', hlo', h0]; omega
      have := h j this
      have e : (a + 1) * 2 ^ t = a * 2 ^ t + 2 ^ t := by ring
      have hP := Nat.two_pow_pos t
      simp only [hlen', hlo'] at hj ⊢
      omega
  have hlen : ∀ j, len' j ≤ 2 ^ t := by
    intro j; simp only [hlen', hlo']
    have : (a + 1) * 2 ^ t = a * 2 ^ t + 2 ^ t := by ring
    have hP := Nat.two_pow_pos t
    omega
  rw [hmarks]
  simp only [hcount]
  rcases hanc' with h | h
  · exact interval_bound π hκ t hblock lo' len' hlen h.window
  · exact interval_bound π hκ t hblock lo' len' hlen h.window

/-- Summed over any set of nodes of height `t`: at most `4κ (t+1)³ J`, since the nodes split each
interval into disjoint pieces. -/
theorem nodes_bound (π : ℕ → Equiv.Perm (Fin w)) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℕ)
    (hblock : ∀ h ≤ t, ∀ (a : ℕ) (f : Fin w → ℝ), ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ h), f ((π (a * 2 ^ h + b)).symm k)) ^ 2 ≤
        κ * 2 ^ h * ∑ k, f k ^ 2)
    (lo len : Fin w → ℕ) {b : ℕ} (hanc : Anchored lo len b) (A : Finset ℕ) :
    ∑ a ∈ A, ∑ k, ((nodeCount π lo len t a k : ℝ) - nodeMarks lo len t a / w) ^ 2 ≤
      4 * κ * (t + 1) ^ 3 * (∑ j, len j : ℕ) := by
  have hsum : ∑ a ∈ A, nodeMarks lo len t a ≤ ∑ j, len j := by
    unfold nodeMarks
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    simp only [card_filter]
    rw [sum_comm]
    calc ∑ i ∈ Ico (lo j) (lo j + len j), ∑ a ∈ A, (if i / 2 ^ t = a then 1 else 0)
        ≤ ∑ i ∈ Ico (lo j) (lo j + len j), 1 := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_ite_eq]
          split_ifs <;> omega
      _ = len j := by rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul, mul_one]
  calc ∑ a ∈ A, ∑ k, ((nodeCount π lo len t a k : ℝ) - nodeMarks lo len t a / w) ^ 2
      ≤ ∑ a ∈ A, 4 * κ * ((t : ℝ) + 1) ^ 3 * nodeMarks lo len t a :=
        sum_le_sum fun a _ => node_bound π hκ t hblock lo len hanc a
    _ = 4 * κ * ((t : ℝ) + 1) ^ 3 * (∑ a ∈ A, nodeMarks lo len t a : ℕ) := by
        rw [Nat.cast_sum, mul_sum]
    _ ≤ 4 * κ * (t + 1) ^ 3 * (∑ j, len j : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)

/-- **The bound within one aligned node**: the node's marks, with `t` in place of `s` and the
node's mark count in place of `J`. -/
theorem mixer_node (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (a : ℕ) :
    ∑ k, ((nodeCount (rowPerm σ s) lo len t a k : ℝ) - nodeMarks lo len t a / w) ^ 2 ≤
      144 * (t + 1) ^ 5 * nodeMarks lo len t a :=
  (node_bound (rowPerm σ s) (κ := 36 * ((t : ℝ) + 1) ^ 2) (by positivity) t
    (rowPerm_block σ hσ hts) lo len hanc a).trans (le_of_eq (by ring))

/-- **The squared norms add up over disjoint aligned nodes**: over any set of nodes of height `t`,
the node-wise centered squared norms total at most `144 (t+1)^5 J`. -/
theorem mixer_nodes (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (A : Finset ℕ) :
    ∑ a ∈ A, ∑ k, ((nodeCount (rowPerm σ s) lo len t a k : ℝ) - nodeMarks lo len t a / w) ^ 2 ≤
      144 * (t + 1) ^ 5 * (∑ j, len j : ℕ) :=
  (nodes_bound (rowPerm σ s) (κ := 36 * ((t : ℝ) + 1) ^ 2) (by positivity) t
    (rowPerm_block σ hσ hts) lo len hanc A).trans (le_of_eq (by ring))

/-- The node bound for the inverse permutations. -/
theorem mixer_node_inv (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (a : ℕ) :
    ∑ k, ((nodeCount (fun i => (rowPerm σ s i).symm) lo len t a k : ℝ) -
        nodeMarks lo len t a / w) ^ 2 ≤ 144 * (t + 1) ^ 5 * nodeMarks lo len t a :=
  (node_bound (fun i => (rowPerm σ s i).symm) (κ := 36 * ((t : ℝ) + 1) ^ 2) (by positivity) t
    (rowPerm_block_inv σ hσ hts) lo len hanc a).trans (le_of_eq (by ring))

/-- The sum over nodes for the inverse permutations. -/
theorem mixer_nodes_inv (hσ : Spectral σ) {s t b : ℕ} (hts : t ≤ s) (lo len : Fin w → ℕ)
    (hanc : Anchored lo len b) (A : Finset ℕ) :
    ∑ a ∈ A, ∑ k, ((nodeCount (fun i => (rowPerm σ s i).symm) lo len t a k : ℝ) -
        nodeMarks lo len t a / w) ^ 2 ≤ 144 * (t + 1) ^ 5 * (∑ j, len j : ℕ) :=
  (nodes_bound (fun i => (rowPerm σ s i).symm) (κ := 36 * ((t : ℝ) + 1) ^ 2) (by positivity) t
    (rowPerm_block_inv σ hσ hts) lo len hanc A).trans (le_of_eq (by ring))

/-! ### The manuscript's form -/

theorem two_pow_clog_le {p : ℕ} (hp : 1 ≤ p) : 2 ^ Nat.clog 2 p ≤ 2 * p := by
  rcases Nat.lt_or_ge 1 p with h | h
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
    have hc : 0 < Nat.clog 2 p := Nat.clog_pos one_lt_two h
    calc 2 ^ Nat.clog 2 p = 2 * 2 ^ (Nat.clog 2 p).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
      _ ≤ 2 * p := by omega
  · have : p = 1 := by omega
    subst this; simp

theorem clog_succ_le_log {p : ℕ} (hp : 1 ≤ p) :
    (Nat.clog 2 p : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log (2 * p) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (Nat.clog 2 p : ℝ) * Real.log 2 ≤ Real.log (2 * p) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast two_pow_clog_le hp)
  have h2 : Real.log 2 ≤ Real.log (2 * p) := Real.log_le_log (by norm_num) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  linarith

/-- **Lemma 6 in the manuscript's form**: one absolute constant `C` such that, for every number of
columns `w` and graph `σ` with `Spectral σ`, every band height `p ≥ 1` (rows written with
`⌈log₂ p⌉` digits) and all anchored marks inside the band,
`Σ_k (y_k − J/w)² ≤ C log(2p)^5 J`, i.e. `‖y − ȳ1‖₂ = O(log^{5/2}(2p) √J)`. -/
theorem mixer_log : ∃ C : ℝ, 0 < C ∧ ∀ (w : ℕ) (σ : Fin 3 → Equiv.Perm (Fin w)), Spectral σ →
    ∀ (p b : ℕ) (lo len : Fin w → ℕ), 1 ≤ p → Anchored lo len b → (∀ j, lo j + len j ≤ p) →
      ∑ k, ((mixCount (rowPerm σ (Nat.clog 2 p)) lo len k : ℝ) - (∑ j, len j : ℕ) / w) ^ 2 ≤
        C * Real.log (2 * p) ^ 5 * (∑ j, len j : ℕ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨144 * (2 / Real.log 2) ^ 5, by positivity, fun w σ hσ p b lo len hp hanc hin => ?_⟩
  refine (mixer_band σ hσ lo len hanc hin).trans ?_
  have h1 := clog_succ_le_log hp
  have h5 : ((Nat.clog 2 p : ℝ) + 1) ^ 5 ≤ (2 / Real.log 2 * Real.log (2 * p)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) h1 5
  rw [mul_pow] at h5
  have hJ : (0 : ℝ) ≤ (∑ j, len j : ℕ) := Nat.cast_nonneg _
  calc 144 * ((Nat.clog 2 p : ℝ) + 1) ^ 5 * (∑ j, len j : ℕ)
      ≤ 144 * ((2 / Real.log 2) ^ 5 * Real.log (2 * p) ^ 5) * (∑ j, len j : ℕ) := by
        gcongr
    _ = 144 * (2 / Real.log 2) ^ 5 * Real.log (2 * p) ^ 5 * (∑ j, len j : ℕ) := by ring

end Mixer

end ExplicitMajority
