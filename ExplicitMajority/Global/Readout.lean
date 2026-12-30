import ExplicitMajority.Global.Construction

/-!
# Reading the final density gap

Appendix D of the original manuscript, now the density argument in §5.7 "Proof of Theorem 1",
with the reader of Lemma 8 as a hypothesis.

* `IsDensityReader G ρ read` is Lemma 8's interface. On `m ≥ 1` inputs, `read m c` accepts every
  input of density at least `1/2 + 1/G` and rejects every input of density at most `1/2 - 1/G`.
  The two promises are written without division: `2m ≤ G (2 weight - m)` and
  `2m ≤ G (m - 2 weight)`. For input costs `c` its weighted cost is at most `ρ m` times their sum.
  `isDensityReader_naive` shows the interface can be met (by an exact majority of exponential
  size).
* `densityReadout read keep r c` reads the first `keep` wires of a layout together with `r` added
  ones. The added ones are constants and cost nothing.
* `ReadoutGeometry` is what the paper's argument uses about the final layout. The kept prefix is
  balanced between the signs, `4 (keep + r) ≤ G r` (that is, `ξ⁻¹ ≤ G` for the gap
  `ξ = r / (4 (keep + r))` of the paper), and `r ≥ 1`. In addition the omitted wires hold at most
  `r/4` marks on each sign; acceptance uses the bound on omitted low ones, rejection the bound on
  omitted high zeros.

If the signed difference is `0`, the population has `2 · ones - size = 2 (σ - u_O + w_O) + r ≥
r/2`. If it is `-r`, the same quantity is at most `-r/2` (`two_weight_pop_sub`). Hence the reader
accepts in the first case and rejects in the second (`densityReadout_accept`,
`densityReadout_reject`), with multiplier `ρ (keep + r)` (`densityReadout_cost`).
`Construction.leaves_build_le_of_density` is the resulting size bound, with its two appearances
of `d`: in `(B d)^{t_*}` from the copies, and in the readout population `keep_f + d^{t_*} B^{t_*}`.
-/

namespace ExplicitMajority.Global

open Formula

/-- Lemma 8's interface: a monotone formula reading a density gap of size `1/G` on `m ≥ 1`
inputs, with weighted multiplier `ρ m` on arbitrary input costs. -/
structure IsDensityReader (G : ℕ) (ρ : ℕ → ℝ)
    (read : (m : ℕ) → (Fin m → ℕ) → Formula (Fin m)) : Prop where
  accepts : ∀ (m : ℕ) (c : Fin m → ℕ) (y : Fin m → Bool), 0 < m →
    2 * (m : ℤ) ≤ G * (2 * (weight y : ℤ) - m) → (read m c).eval y = true
  rejects : ∀ (m : ℕ) (c : Fin m → ℕ) (y : Fin m → Bool), 0 < m →
    2 * (m : ℤ) ≤ G * ((m : ℤ) - 2 * weight y) → (read m c).eval y = false
  cost : ∀ (m : ℕ) (c : Fin m → ℕ),
    (((read m c).charge c : ℕ) : ℝ) ≤ ρ m * ∑ i, (c i : ℝ)

/-- The population read at the end: the first `keep` wires, then `r` added ones. -/
def popInput {k : ℕ} (keep r : ℕ) (i : Fin (keep + r)) : Formula (Fin k) :=
  if h : i.val < keep ∧ i.val < k then .var ⟨i.val, h.2⟩ else .const true

/-- The costs of the population: those of the kept wires, zero for the added ones. -/
def popCost {k : ℕ} (keep r : ℕ) (c : Fin k → ℕ) (i : Fin (keep + r)) : ℕ :=
  if h : i.val < keep ∧ i.val < k then c ⟨i.val, h.2⟩ else 0

/-- Read the first `keep` wires together with `r` added ones. -/
def densityReadout (read : (m : ℕ) → (Fin m → ℕ) → Formula (Fin m)) {k : ℕ} (keep r : ℕ)
    (c : Fin k → ℕ) : Formula (Fin k) :=
  (read (keep + r) (popCost keep r c)).subst (popInput keep r)

/-- The low ones among the omitted wires (those of index at least `keep`). -/
def omittedLowOnes {k : ℕ} (keep : ℕ) (high y : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun w => keep ≤ w.val ∧ high w = false ∧ y w = true).card

/-- The high zeros among the omitted wires (those of index at least `keep`). -/
def omittedHighZeros {k : ℕ} (keep : ℕ) (high y : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun w => keep ≤ w.val ∧ high w = true ∧ y w = false).card

/-- What the density argument uses about the layout that is read: the kept prefix is balanced
between the signs, the gap `ξ = r / (4 (keep + r))` satisfies `ξ⁻¹ ≤ G`, and `r ≥ 1`. -/
structure ReadoutGeometry {k : ℕ} (G : ℕ) (high : Fin k → Bool) (r keep : ℕ) : Prop where
  keep_le : keep ≤ k
  balanced : (Finset.univ.filter fun w : Fin k => w.val < keep ∧ high w = true).card =
    (Finset.univ.filter fun w : Fin k => w.val < keep ∧ high w = false).card
  gap : 4 * (keep + r) ≤ G * r
  pos : 0 < r

/-- A sum over `Fin k` splits into the first `keep` indices and the rest. -/
theorem sum_split_castLE {M : Type*} [AddCommMonoid M] {k keep : ℕ} (h : keep ≤ k)
    (f : Fin k → M) :
    ∑ w, f w = ∑ j : Fin keep, f (Fin.castLE h j) + ∑ w, if keep ≤ w.val then f w else 0 := by
  have h1 : ∑ w, f w =
      ∑ w, (if w.val < keep then f w else 0) + ∑ w, if keep ≤ w.val then f w else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w.val < keep
    · simp [hw, show ¬keep ≤ w.val by omega]
    · simp [hw, show keep ≤ w.val by omega]
  have h2 : ∑ w, (if w.val < keep then f w else 0) = ∑ j : Fin keep, f (Fin.castLE h j) := by
    rw [← Finset.sum_filter]
    have hmap : Finset.univ.filter (fun w : Fin k => w.val < keep) =
        Finset.univ.map (Fin.castLEEmb h) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hw
        exact ⟨⟨w.val, hw⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hmap, Finset.sum_map]
    rfl
  rw [h1, h2]

/-- **The count behind the density argument.** For the population read by `densityReadout`,
twice the number of ones minus the size is `2 (σ - u_O + w_O) + r`, where `σ` is the signed
difference and `u_O`, `w_O` count the omitted marks. -/
theorem two_weight_pop_sub {k G : ℕ} {high : Fin k → Bool} {r keep : ℕ}
    (hg : ReadoutGeometry G high r keep) (y : Fin k → Bool) :
    2 * (weight (fun i : Fin (keep + r) => (popInput (k := k) keep r i).eval y) : ℤ) -
        ((keep + r : ℕ) : ℤ) =
      2 * (signedDiff high y - omittedLowOnes keep high y + omittedHighZeros keep high y) + r := by
  have hk := hg.keep_le
  set lo : Fin k → ℤ := fun w => if high w = false ∧ y w = true then 1 else 0 with hlo
  set hz : Fin k → ℤ := fun w => if high w = true ∧ y w = false then 1 else 0 with hhz
  set hi : Fin k → ℤ := fun w => if high w = true then 1 else 0 with hhi
  set lw : Fin k → ℤ := fun w => if high w = false then 1 else 0 with hlw
  set on : Fin k → ℤ := fun w => if y w = true then 1 else 0 with hon
  -- the population holds the kept wires and `r` added ones
  have F1 : (weight (fun i : Fin (keep + r) => (popInput (k := k) keep r i).eval y) : ℤ) =
      ∑ j : Fin keep, on (Fin.castLE hk j) + r := by
    simp only [weight, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castAdd r j).val < keep ∧ (Fin.castAdd r j).val < k :=
        ⟨j.isLt, lt_of_lt_of_le j.isLt hk⟩
      simp only [popInput, hj, and_self, ↓reduceDIte, eval, hon]
      rfl
    · have hr : ∀ j : Fin r, (popInput (k := k) keep r (Fin.natAdd keep j)).eval y = true := by
        intro j
        have hj : ¬((Fin.natAdd keep j).val < keep ∧ (Fin.natAdd keep j).val < k) := by
          simp
        simp only [popInput, hj, ↓reduceDIte, eval]
      simp [hr]
  -- the signed difference and the omitted marks as sums
  have F2 : signedDiff high y = ∑ w, lo w - ∑ w, hz w := by
    simp only [signedDiff, lowOnes, highZeros, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, hlo, hhz]
  have F3a : (omittedLowOnes keep high y : ℤ) = ∑ w, if keep ≤ w.val then lo w else 0 := by
    simp only [omittedLowOnes, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, hlo]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : keep ≤ w.val <;> simp [h1]
  have F3b : (omittedHighZeros keep high y : ℤ) = ∑ w, if keep ≤ w.val then hz w else 0 := by
    simp only [omittedHighZeros, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, hhz]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : keep ≤ w.val <;> simp [h1]
  have F4a := sum_split_castLE hk lo
  have F4b := sum_split_castLE hk hz
  -- the kept prefix is balanced and has `keep` wires
  have kept : ∀ b : Bool,
      (((Finset.univ.filter fun w : Fin k => w.val < keep ∧ high w = b).card : ℕ) : ℤ) =
        ∑ j : Fin keep, if high (Fin.castLE hk j) = b then 1 else 0 := by
    intro b
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_split_castLE hk]
    have h0 : (∑ w : Fin k, if keep ≤ w.val then
        (if w.val < keep ∧ high w = b then (1 : ℤ) else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : keep ≤ w.val
      · simp [h1, show ¬w.val < keep by omega]
      · simp [h1]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.val_castLE, j.isLt]
  have F5 : ∑ j : Fin keep, hi (Fin.castLE hk j) = ∑ j : Fin keep, lw (Fin.castLE hk j) := by
    have hb : (((Finset.univ.filter fun w : Fin k => w.val < keep ∧ high w = true).card : ℕ) : ℤ)
        = ((Finset.univ.filter fun w : Fin k => w.val < keep ∧ high w = false).card : ℕ) := by
      exact_mod_cast hg.balanced
    rw [kept true, kept false] at hb
    simpa only [hhi, hlw] using hb
  have F6 : ∑ j : Fin keep, hi (Fin.castLE hk j) + ∑ j : Fin keep, lw (Fin.castLE hk j) =
      keep := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin keep, hi (Fin.castLE hk j) + lw (Fin.castLE hk j) = 1 := by
      intro j
      simp only [hhi, hlw]
      cases high (Fin.castLE hk j) <;> simp
    simp [h1]
  have F7 : ∑ j : Fin keep, on (Fin.castLE hk j) =
      ∑ j : Fin keep, lo (Fin.castLE hk j) + ∑ j : Fin keep, hi (Fin.castLE hk j) -
        ∑ j : Fin keep, hz (Fin.castLE hk j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hon, hlo, hhi, hhz]
    cases high (Fin.castLE hk j) <;> cases y (Fin.castLE hk j) <;> simp
  rw [F1, F2, F3a, F3b]
  push_cast
  linarith

/-- **Density readout, accepting.** On a state with signed difference `0` and at most `r/4`
omitted low ones, the density readout accepts. -/
theorem densityReadout_accept {G : ℕ} {ρ : ℕ → ℝ}
    {read : (m : ℕ) → (Fin m → ℕ) → Formula (Fin m)} (hread : IsDensityReader G ρ read)
    {k : ℕ} {high : Fin k → Bool} {r keep : ℕ} (hg : ReadoutGeometry G high r keep)
    (c : Fin k → ℕ) (y : Fin k → Bool) (hlo : 4 * omittedLowOnes keep high y ≤ r)
    (hσ : signedDiff high y = 0) :
    (densityReadout read keep r c).eval y = true := by
  have key := two_weight_pop_sub hg y
  rw [densityReadout, eval_subst]
  refine hread.accepts (keep + r) _ _ (by have := hg.pos; omega) ?_
  have hgap : (4 * ((keep : ℤ) + r)) ≤ G * r := by exact_mod_cast hg.gap
  have hX : (r : ℤ) ≤ 2 * (2 * (weight (fun i : Fin (keep + r) =>
      (popInput (k := k) keep r i).eval y) : ℤ) - ((keep + r : ℕ) : ℤ)) := by
    rw [key, hσ]
    omega
  have hG : (0 : ℤ) ≤ G := by positivity
  have hmul := mul_le_mul_of_nonneg_left hX hG
  push_cast at hmul ⊢
  linarith

/-- **Density readout, rejecting.** On a state with signed difference `-r` and at most `r/4`
omitted high zeros, the density readout rejects. -/
theorem densityReadout_reject {G : ℕ} {ρ : ℕ → ℝ}
    {read : (m : ℕ) → (Fin m → ℕ) → Formula (Fin m)} (hread : IsDensityReader G ρ read)
    {k : ℕ} {high : Fin k → Bool} {r keep : ℕ} (hg : ReadoutGeometry G high r keep)
    (c : Fin k → ℕ) (y : Fin k → Bool) (hhz : 4 * omittedHighZeros keep high y ≤ r)
    (hσ : signedDiff high y = -(r : ℤ)) :
    (densityReadout read keep r c).eval y = false := by
  have key := two_weight_pop_sub hg y
  rw [densityReadout, eval_subst]
  refine hread.rejects (keep + r) _ _ (by have := hg.pos; omega) ?_
  have hgap : (4 * ((keep : ℤ) + r)) ≤ G * r := by exact_mod_cast hg.gap
  have hX : (r : ℤ) ≤ 2 * (((keep + r : ℕ) : ℤ) - 2 * (weight (fun i : Fin (keep + r) =>
      (popInput (k := k) keep r i).eval y) : ℤ)) := by
    have := key
    rw [hσ] at this
    omega
  have hG : (0 : ℤ) ≤ G := by positivity
  have hmul := mul_le_mul_of_nonneg_left hX hG
  push_cast at hmul ⊢
  linarith

/-- **Density readout, cost.** The weighted multiplier is that of the reader on `keep + r`
inputs: the added ones are constants, and only the kept wires are charged. -/
theorem densityReadout_cost {G : ℕ} {ρ : ℕ → ℝ}
    {read : (m : ℕ) → (Fin m → ℕ) → Formula (Fin m)} (hread : IsDensityReader G ρ read)
    {k : ℕ} (keep r : ℕ) (hk : keep ≤ k) (hρ : 0 ≤ ρ (keep + r)) (c : Fin k → ℕ) :
    (((densityReadout read keep r c).charge c : ℕ) : ℝ) ≤ ρ (keep + r) * ∑ w, (c w : ℝ) := by
  have hpc : (fun i => (popInput (k := k) keep r i).charge c) = popCost keep r c := by
    funext i
    unfold popInput popCost
    split <;> simp
  rw [densityReadout, charge_subst, hpc]
  have hsum : (∑ i, (popCost keep r c i : ℝ)) ≤ ∑ w, (c w : ℝ) := by
    rw [Fin.sum_univ_add]
    have h1 : ∀ j : Fin keep, (popCost keep r c (Fin.castAdd r j) : ℝ) = c (Fin.castLE hk j) := by
      intro j
      have hj : (Fin.castAdd r j).val < keep ∧ (Fin.castAdd r j).val < k :=
        ⟨j.isLt, lt_of_lt_of_le j.isLt hk⟩
      simp only [popCost, hj, and_self, ↓reduceDIte]
      rfl
    have h2 : ∀ j : Fin r, (popCost keep r c (Fin.natAdd keep j) : ℝ) = 0 := by
      intro j
      have hj : ¬((Fin.natAdd keep j).val < keep ∧ (Fin.natAdd keep j).val < k) := by
        simp
      simp only [popCost, hj, ↓reduceDIte, Nat.cast_zero]
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
    rw [sum_split_castLE hk (fun w => (c w : ℝ))]
    have h3 : (0 : ℝ) ≤ ∑ w : Fin k, if keep ≤ w.val then (c w : ℝ) else 0 :=
      Finset.sum_nonneg fun w _ => by split <;> positivity
    linarith
  calc _ ≤ ρ (keep + r) * ∑ i, (popCost keep r c i : ℝ) := hread.cost _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hρ

/-- The weighted cost of a formula is at most its number of leaves times the total weight. -/
theorem charge_le_leaves_mul_sum {k : ℕ} (c : Fin k → ℕ) (f : Formula (Fin k)) :
    ((f.charge c : ℕ) : ℝ) ≤ f.leaves * ∑ w, (c w : ℝ) := by
  induction f with
  | var i =>
    simp only [charge, leaves, Nat.cast_one, one_mul]
    exact Finset.single_le_sum (f := fun w => (c w : ℝ)) (fun w _ => by positivity)
      (Finset.mem_univ i)
  | const b => simp
  | and f g ihf ihg =>
    simp only [charge, leaves]
    push_cast
    linarith [add_mul (f.leaves : ℝ) g.leaves (∑ w, (c w : ℝ))]
  | or f g ihf ihg =>
    simp only [charge, leaves]
    push_cast
    linarith [add_mul (f.leaves : ℝ) g.leaves (∑ w, (c w : ℝ))]

/-- The exact majority `atLeast m ⌈m/2⌉` is a density reader for every `G`, with an exponential
multiplier. So `IsDensityReader` can be met. -/
theorem isDensityReader_naive (G : ℕ) :
    IsDensityReader G (fun m => (2 : ℝ) ^ m) (fun m _ => atLeast m ((m + 1) / 2)) where
  accepts m c y hm h := by
    rw [eval_atLeast, decide_eq_true_iff]
    have hG : (0 : ℤ) ≤ G := by positivity
    have hpos : 0 < 2 * (weight y : ℤ) - m := by
      by_contra hneg
      have hle := not_lt.mp hneg
      have := mul_le_mul_of_nonneg_left hle hG
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      linarith
    omega
  rejects m c y hm h := by
    rw [eval_atLeast, decide_eq_false_iff_not]
    have hG : (0 : ℤ) ≤ G := by positivity
    have hpos : 0 < (m : ℤ) - 2 * weight y := by
      by_contra hneg
      have hle := not_lt.mp hneg
      have := mul_le_mul_of_nonneg_left hle hG
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      linarith
    omega
  cost m c := by
    calc _ ≤ ((atLeast m ((m + 1) / 2)).leaves : ℝ) * ∑ i, (c i : ℝ) :=
          charge_le_leaves_mul_sum c _
      _ ≤ (2 : ℝ) ^ m * ∑ i, (c i : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => by positivity)
          exact_mod_cast (leaves_atLeast_lt m _).le

namespace Construction

variable {P : Params} (K : Construction P)

/-- **The size bound with a density readout: the two appearances of `d`.** If the readout of
`K` reads the first `keep ℓ` wires and `r` added ones with a density reader of multiplier `ρr`,
then `leaves (K.build n j) ≤ ρr (keep_f + d^{t_*} B^{t_*}) · (B d μ)^{t_*} · κ₀ C₀`. One factor
`d` per round comes from the copies, in `(B d μ)^{t_*}`; the other measures the readout
population, whose `r` added ones are the `d^{t_*} B^{t_*}` final baselines. -/
theorem leaves_build_le_of_density {G : ℕ} {κ₀ μ : ℝ} {ρr : ℕ → ℝ}
    {read : (m : ℕ) → (Fin m → ℕ) → Formula (Fin m)} (hread : IsDensityReader G ρr read)
    (keep : K.Lay → ℕ) (hkeep : ∀ ℓ, keep ℓ ≤ K.size ℓ)
    (hR : ∀ ℓ c, K.readout ℓ c = densityReadout read (keep ℓ) (K.baselines ℓ) c)
    (hK : K.Sound)
    (hinit : ∀ t, (∑ w, ((K.initWiring t w).leaves : ℝ)) ≤ κ₀ * P.cap t)
    (hround : ∀ (ℓ : K.Lay) (c : Fin (K.size ℓ) → ℕ),
      (∑ w, (((K.roundWiring ℓ c w).charge c : ℕ) : ℝ)) ≤
        ((P.B * P.d : ℕ) : ℝ) * μ * ∑ w, (c w : ℝ))
    (hμ : 0 ≤ μ) (hρ : ∀ m, 0 ≤ ρr m) (n : ℕ) (j : Fin n) :
    ((K.build n j).leaves : ℝ) ≤
      ρr (keep (K.finalLay n) + P.d ^ P.rounds n * P.B ^ P.rounds n) *
        (((P.B * P.d : ℕ) : ℝ) * μ) ^ P.rounds n * (κ₀ * P.cap (P.rounds n)) := by
  have hC : K.CostBound κ₀ μ fun ℓ => ρr (keep ℓ + K.baselines ℓ) :=
    { init_cost := hinit
      round_cost := hround
      readout_cost := fun ℓ c => by
        rw [hR]
        exact densityReadout_cost hread (keep ℓ) (K.baselines ℓ) (hkeep ℓ) (hρ _) c }
  have h := K.leaves_build_le hC hμ (fun ℓ => hρ _) n j
  simp only [K.baselines_finalLay hK] at h
  exact h

end Construction

end ExplicitMajority.Global
