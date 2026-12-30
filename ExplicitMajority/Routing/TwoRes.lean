import ExplicitMajority.Mixer.RowMixer

/-!
# Mixing one side level at two resolutions

Manuscript §6.1, Lemma "Two resolutions", the mixing part. The full rows of a band are indexed by
`ρ = t h + e` with `0 ≤ e < h = 2^η`. "On the `z` labels take two families of row permutations
`π_e` and `π'_t` from Lemma 6. Permute row `ρ` by `π_e π'_t` and place it in lane `e` of the
resulting intermediate column." Here `π_e = rowPerm σ η e` and `π'_t = rowPerm σ' s' t` for two
graphs `σ, σ'` with the provider's guarantee, and `twoResPerm σ σ' η s' ρ` applies `π'_t` first.

* `twoRes_block`: the block sums of the composed permutations. "On an aligned dyadic block of
  length below `h`, `t` is fixed and `e` varies over an aligned block. At length at least `h` the
  sum factors as `(Σ_e π_e)(Σ_{t∈I} π'_t)`." With (walk-block) for both families, every aligned
  block of `2^g ≤ 2^τ` rows (`τ ≤ η + s'`) has squared bound `1296 (τ+1)^4 2^g`.
* `twoRes_intermediate`: the interval argument (`interval_bound`) then gives, for anchored marks of
  length at most `2^τ`, `Σ_k (y_k − J/w)² ≤ 5184 (τ+1)^7 J` on the intermediate columns: the
  manuscript's centered norm `O(T^{7/2} √J')`.
* `twoRes_lane`: "Within a fixed fine lane, `π_e` is fixed and the indices `t` form an anchored
  band." The marks of lane `e` are the rows `t` of the intervals `[laneLo, laneLo + laneLen)`
  (`mem_lane_iff`), anchored again, and their counts are those of the `t`-family permuted by `π_e`
  (`laneCount_eq`); the row mixer gives `144 (τ'+1)^5 J_e`, the manuscript's `O(T^{5/2} √J'_e)`.
* `group_sq_le`: "Grouping `f` intermediate columns inflates their centered norm by at most `√f`":
  summing deviations over groups of at most `f` columns multiplies the squared norm by at most `f`.
-/

namespace ExplicitMajority

namespace Routing

open Finset Mixer

variable {w : ℕ} (σ σ' : Fin 3 → Equiv.Perm (Fin w))

/-- The two-resolution row permutation of row `ρ = t 2^η + e` (`e < 2^η`): first `π'_t` (rows
written with `s'` digits), then `π_e` (`η` digits), i.e. `π_e π'_t`. -/
def twoResPerm (η s' ρ : ℕ) : Equiv.Perm (Fin w) :=
  (rowPerm σ' s' (ρ / 2 ^ η)).trans (rowPerm σ η (ρ % 2 ^ η))

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m n : ℕ) :
    ∑ b ∈ range (m * n), F b = ∑ b₁ ∈ range m, ∑ e ∈ range n, F (b₁ * n + e) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem div_mod_two_pow {η e t : ℕ} (he : e < 2 ^ η) :
    (t * 2 ^ η + e) / 2 ^ η = t ∧ (t * 2 ^ η + e) % 2 ^ η = e := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos η), Nat.div_eq_of_lt he,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

/-- **The block sums of the composed permutations**: every aligned block of `2^g` rows, `g ≤ τ`,
has squared bound `1296 (τ+1)^4 2^g` on vectors of sum zero, when `τ ≤ η + s'`. -/
theorem twoRes_block (hσ : Spectral σ) (hσ' : Spectral σ') {η s' τ : ℕ} (hτ : τ ≤ η + s') :
    ∀ g ≤ τ, ∀ (a : ℕ) (f : Fin w → ℝ), ∑ k, f k = 0 →
      ∑ k, (∑ b ∈ range (2 ^ g), f ((twoResPerm σ σ' η s' (a * 2 ^ g + b)).symm k)) ^ 2 ≤
        1296 * ((τ : ℝ) + 1) ^ 4 * 2 ^ g * ∑ k, f k ^ 2 := by
  intro g hg a f hf
  have hY : (0 : ℝ) ≤ ∑ k, f k ^ 2 := sum_sq_nonneg f
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) + 1 := by linarith [(Nat.cast_nonneg τ : (0 : ℝ) ≤ τ)]
  rcases le_or_gt g η with hgη | hgη
  · -- a block below `h`: `t` is fixed, `e` runs over an aligned block
    set d := η - g
    have hη : 2 ^ η = 2 ^ d * 2 ^ g := by rw [← pow_add]; congr 1; omega
    set a₁ := a / 2 ^ d
    set a₀ := a % 2 ^ d
    have ha : a = a₁ * 2 ^ d + a₀ := (Nat.div_add_mod' a (2 ^ d)).symm
    have ha₀ : a₀ < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have hrow : ∀ b ∈ range (2 ^ g),
        twoResPerm σ σ' η s' (a * 2 ^ g + b) =
          (rowPerm σ' s' a₁).trans (rowPerm σ η (a₀ * 2 ^ g + b)) := by
      intro b hb
      have hb' := mem_range.mp hb
      have hlt : a₀ * 2 ^ g + b < 2 ^ η := by
        rw [hη]
        calc a₀ * 2 ^ g + b < a₀ * 2 ^ g + 2 ^ g := by omega
          _ = (a₀ + 1) * 2 ^ g := by ring
          _ ≤ 2 ^ d * 2 ^ g := Nat.mul_le_mul_right _ ha₀
      have heq : a * 2 ^ g + b = a₁ * 2 ^ η + (a₀ * 2 ^ g + b) := by rw [ha, hη]; ring
      obtain ⟨h1, h2⟩ := div_mod_two_pow (t := a₁) hlt
      rw [twoResPerm, heq, h1, h2]
    have hsum : ∀ k, ∑ b ∈ range (2 ^ g), f ((twoResPerm σ σ' η s' (a * 2 ^ g + b)).symm k) =
        ∑ b ∈ range (2 ^ g), (push (rowPerm σ' s' a₁) f) ((rowPerm σ η (a₀ * 2 ^ g + b)).symm k) := by
      intro k
      refine sum_congr rfl fun b hb => ?_
      rw [hrow b hb]
      rfl
    simp only [hsum]
    refine (walk_block σ hσ hgη a₀ (push (rowPerm σ' s' a₁) f) (by rw [sum_push, hf])).trans ?_
    rw [sum_sq_push]
    have hg1 : ((g : ℝ) + 1) ^ 2 ≤ ((τ : ℝ) + 1) ^ 4 := by
      have : (g : ℝ) + 1 ≤ (τ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hg
      calc ((g : ℝ) + 1) ^ 2 ≤ ((τ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ ≤ ((τ : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hτ1 (by norm_num)
    have h2 : (0 : ℝ) ≤ 2 ^ g * ∑ k, f k ^ 2 := mul_nonneg (by positivity) hY
    nlinarith
  · -- a block of at least `h` rows: `t` runs over an aligned block, `e` over all of `[0, h)`
    set g' := g - η
    have hg' : 2 ^ g = 2 ^ g' * 2 ^ η := by rw [← pow_add]; congr 1; omega
    have hg's : g' ≤ s' := by omega
    set F : Fin w → ℝ := fun x => ∑ b₁ ∈ range (2 ^ g'),
      f ((rowPerm σ' s' (a * 2 ^ g' + b₁)).symm x) with hF
    have hsum : ∀ k, ∑ b ∈ range (2 ^ g), f ((twoResPerm σ σ' η s' (a * 2 ^ g + b)).symm k) =
        ∑ e ∈ range (2 ^ η), F ((rowPerm σ η (0 * 2 ^ η + e)).symm k) := by
      intro k
      rw [hg', sum_range_mul, sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [hF]
      refine sum_congr rfl fun b₁ _ => ?_
      have he' := mem_range.mp he
      have heq : a * (2 ^ g' * 2 ^ η) + (b₁ * 2 ^ η + e) = (a * 2 ^ g' + b₁) * 2 ^ η + e := by ring
      obtain ⟨h1, h2⟩ := div_mod_two_pow (t := a * 2 ^ g' + b₁) he'
      rw [twoResPerm, heq, h1, h2, Nat.zero_mul, Nat.zero_add]
      rfl
    simp only [hsum]
    have hF0 : ∑ x, F x = 0 := by
      rw [hF, sum_comm]
      refine sum_eq_zero fun b₁ _ => ?_
      rw [Equiv.sum_comp (rowPerm σ' s' (a * 2 ^ g' + b₁)).symm f, hf]
    have h1 := walk_block σ hσ (le_refl η) 0 F hF0
    have h2 := walk_block σ' hσ' hg's a f hf
    have hFsq : ∑ x, F x ^ 2 ≤ 36 * ((g' : ℝ) + 1) ^ 2 * 2 ^ g' * ∑ k, f k ^ 2 := h2
    refine h1.trans ?_
    have hη1 : ((η : ℝ) + 1) ^ 2 ≤ ((τ : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (by omega : η ≤ τ)) 2
    have hg1 : ((g' : ℝ) + 1) ^ 2 ≤ ((τ : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (by omega : g' ≤ τ)) 2
    have hpow : (2 : ℝ) ^ g = 2 ^ g' * 2 ^ η := by exact_mod_cast hg'
    have hA : (0 : ℝ) ≤ 36 * ((η : ℝ) + 1) ^ 2 * 2 ^ η := by positivity
    calc 36 * ((η : ℝ) + 1) ^ 2 * 2 ^ η * ∑ x, F x ^ 2
        ≤ 36 * ((η : ℝ) + 1) ^ 2 * 2 ^ η * (36 * ((g' : ℝ) + 1) ^ 2 * 2 ^ g' * ∑ k, f k ^ 2) :=
          mul_le_mul_of_nonneg_left hFsq hA
      _ = 1296 * (((η : ℝ) + 1) ^ 2 * ((g' : ℝ) + 1) ^ 2) * (2 ^ g' * 2 ^ η) * ∑ k, f k ^ 2 := by
          ring
      _ ≤ 1296 * (((τ : ℝ) + 1) ^ 2 * ((τ : ℝ) + 1) ^ 2) * (2 ^ g' * 2 ^ η) * ∑ k, f k ^ 2 := by
          gcongr
      _ = 1296 * ((τ : ℝ) + 1) ^ 4 * 2 ^ g * ∑ k, f k ^ 2 := by rw [hpow]; ring

/-- **The intermediate columns** (§6.1): for anchored marks of length at most `2^τ` (`τ ≤ η + s'`),
the counts on the intermediate columns satisfy `Σ_k (y_k − J/w)² ≤ 5184 (τ+1)^7 J`, the squared
form of the manuscript's `O(T^{7/2} √J')`. -/
theorem twoRes_intermediate (hσ : Spectral σ) (hσ' : Spectral σ') {η s' τ b : ℕ}
    (hτ : τ ≤ η + s') (lo len : Fin w → ℕ) (hanc : Anchored lo len b)
    (hlen : ∀ j, len j ≤ 2 ^ τ) :
    ∑ k, ((mixCount (twoResPerm σ σ' η s') lo len k : ℝ) - (∑ j, len j : ℕ) / w) ^ 2 ≤
      5184 * (τ + 1) ^ 7 * (∑ j, len j : ℕ) := by
  refine (interval_bound (twoResPerm σ σ' η s') (κ := 1296 * ((τ : ℝ) + 1) ^ 4) (by positivity) τ
    (twoRes_block σ σ' hσ hσ' hτ) lo len hlen hanc.window).trans (le_of_eq ?_)
  ring

/-! ### Fine lanes -/

/-- Ceiling division `⌈x / H⌉`. -/
def cdiv (x H : ℕ) : ℕ := (x + H - 1) / H

theorem cdiv_le_iff {x H t : ℕ} (hH : 0 < H) : cdiv x H ≤ t ↔ x ≤ t * H := by
  unfold cdiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hH, Nat.succ_mul]
  omega

theorem lt_cdiv_iff {x H t : ℕ} (hH : 0 < H) : t < cdiv x H ↔ t * H < x := by
  rw [← not_le, cdiv_le_iff hH, not_le]

/-- The first row index `t` of lane `e` (rows `t H + e`) in the interval starting at `lo`. -/
def laneLo (H e lo : ℕ) : ℕ := cdiv (lo - e) H

/-- The number of rows of lane `e` in the interval `[lo, lo + len)`. -/
def laneLen (H e lo len : ℕ) : ℕ := cdiv (lo + len - e) H - cdiv (lo - e) H

theorem cdiv_mono {x y H : ℕ} (hH : 0 < H) (h : x ≤ y) : cdiv x H ≤ cdiv y H :=
  Nat.div_le_div_right (by omega)

/-- **The rows of a lane in an interval form an interval**: `t H + e` lies in `[lo, lo + len)`
exactly when `t` lies in `[laneLo, laneLo + laneLen)`. -/
theorem mem_lane_iff {H e : ℕ} (hH : 0 < H) (lo len t : ℕ) :
    (lo ≤ t * H + e ∧ t * H + e < lo + len) ↔
      (laneLo H e lo ≤ t ∧ t < laneLo H e lo + laneLen H e lo len) := by
  have hmono := cdiv_mono (x := lo - e) (y := lo + len - e) hH (by omega)
  have e1 : laneLo H e lo + laneLen H e lo len = cdiv (lo + len - e) H := by
    unfold laneLo laneLen; omega
  rw [e1, laneLo, cdiv_le_iff hH, lt_cdiv_iff hH]
  omega

/-- The marks of lane `e` (rows `ρ` with `ρ % H = e`) that the row permutations `π` send to column
`k`. -/
def laneCount (π : ℕ → Equiv.Perm (Fin w)) (lo len : Fin w → ℕ) (H e : ℕ) (k : Fin w) : ℕ :=
  ∑ j, ((Ico (lo j) (lo j + len j)).filter fun ρ => ρ % H = e ∧ π ρ j = k).card

/-- The counts of lane `e` are those of the `t`-family on the lane's intervals, permuted by
`π_e`. -/
theorem laneCount_eq {η s' e : ℕ} (he : e < 2 ^ η) (lo len : Fin w → ℕ) (k : Fin w) :
    laneCount (twoResPerm σ σ' η s') lo len (2 ^ η) e k =
      mixCount (rowPerm σ' s') (fun j => laneLo (2 ^ η) e (lo j))
        (fun j => laneLen (2 ^ η) e (lo j) (len j)) ((rowPerm σ η e).symm k) := by
  unfold laneCount mixCount
  refine sum_congr rfl fun j _ => ?_
  have hH := Nat.two_pow_pos η
  -- the lane's rows are the images of the `t`-rows under `t ↦ t 2^η + e`
  have hinj : Function.Injective fun t : ℕ => t * 2 ^ η + e := fun t₁ t₂ h12 => by
    have := congrArg (· / 2 ^ η) h12
    simp only [(div_mod_two_pow (t := t₁) he).1, (div_mod_two_pow (t := t₂) he).1] at this
    exact this
  have hset : (Ico (lo j) (lo j + len j)).filter
      (fun ρ => ρ % 2 ^ η = e ∧ twoResPerm σ σ' η s' ρ j = k) =
      ((Ico (laneLo (2 ^ η) e (lo j))
        (laneLo (2 ^ η) e (lo j) + laneLen (2 ^ η) e (lo j) (len j))).filter
          fun t => rowPerm σ' s' t j = (rowPerm σ η e).symm k).map ⟨_, hinj⟩ := by
    ext ρ
    simp only [mem_filter, mem_Ico, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod, hk⟩
      have hρ := Nat.div_add_mod ρ (2 ^ η)
      rw [mul_comm, hmod] at hρ
      refine ⟨ρ / 2 ^ η, ⟨(mem_lane_iff hH (lo j) (len j) _).mp ⟨by omega, by omega⟩, ?_⟩, hρ⟩
      rw [twoResPerm, hmod, Equiv.trans_apply] at hk
      rw [← hk, Equiv.symm_apply_apply]
    · rintro ⟨t, ⟨hmem, hk⟩, rfl⟩
      obtain ⟨h1, h2⟩ := div_mod_two_pow (t := t) he
      refine ⟨(mem_lane_iff hH (lo j) (len j) t).mpr hmem, h2, ?_⟩
      rw [twoResPerm, h1, h2, Equiv.trans_apply, hk, Equiv.apply_symm_apply]
  rw [hset, card_map]

/-- **A fine lane** (§6.1): within lane `e` the counts satisfy the row mixer's bound for the
`t`-family, `Σ_k (y_k − J_e/w)² ≤ 144 (τ'+1)^5 J_e`, where `J_e` counts the marks of the lane, for
anchored marks of length at most `2^{η+τ'}` (`τ' ≤ s'`). -/
theorem twoRes_lane (hσ' : Spectral σ') {η s' τ' b e : ℕ} (hτ' : τ' ≤ s') (he : e < 2 ^ η)
    (lo len : Fin w → ℕ) (hanc : Anchored lo len b) (hlen : ∀ j, len j ≤ 2 ^ (η + τ')) :
    ∑ k, ((laneCount (twoResPerm σ σ' η s') lo len (2 ^ η) e k : ℝ) -
        (∑ j, laneLen (2 ^ η) e (lo j) (len j) : ℕ) / w) ^ 2 ≤
      144 * (τ' + 1) ^ 5 * (∑ j, laneLen (2 ^ η) e (lo j) (len j) : ℕ) := by
  have hH := Nat.two_pow_pos η
  simp only [laneCount_eq σ σ' he]
  rw [Equiv.sum_comp (rowPerm σ η e).symm
    (fun k => ((mixCount (rowPerm σ' s') (fun j => laneLo (2 ^ η) e (lo j))
      (fun j => laneLen (2 ^ η) e (lo j) (len j)) k : ℝ) -
        (∑ j, laneLen (2 ^ η) e (lo j) (len j) : ℕ) / w) ^ 2)]
  have hzero : ∀ j, len j = 0 → laneLen (2 ^ η) e (lo j) (len j) = 0 := by
    intro j h0; simp only [laneLen, h0, Nat.add_zero, Nat.sub_self]
  -- the lane's intervals are anchored again
  have hanc' : ∃ b', Anchored (fun j => laneLo (2 ^ η) e (lo j))
      (fun j => laneLen (2 ^ η) e (lo j) (len j)) b' := by
    rcases hanc with h | h
    · exact ⟨laneLo (2 ^ η) e b, Or.inl fun j hj => by
        have : len j ≠ 0 := fun h0 => hj (hzero j h0)
        simp only [h j this]⟩
    · refine ⟨cdiv (b - e) (2 ^ η), Or.inr fun j hj => ?_⟩
      have : len j ≠ 0 := fun h0 => hj (hzero j h0)
      have hb := h j this
      have hmono := cdiv_mono (x := lo j - e) (y := lo j + len j - e) hH (by omega)
      simp only [laneLo, laneLen]
      rw [hb] at hmono ⊢
      omega
  obtain ⟨b', hb'⟩ := hanc'
  -- and no longer than `2^τ'`
  have hlen2 : ∀ j, laneLen (2 ^ η) e (lo j) (len j) ≤ 2 ^ τ' := by
    intro j
    by_contra hcon
    push Not at hcon
    have hP := Nat.two_pow_pos τ'
    have h0 := (mem_lane_iff hH (e := e) (lo j) (len j) (laneLo (2 ^ η) e (lo j))).mpr
      ⟨le_rfl, by omega⟩
    have h1 := (mem_lane_iff hH (e := e) (lo j) (len j) (laneLo (2 ^ η) e (lo j) + 2 ^ τ')).mpr
      ⟨by omega, by omega⟩
    have hl := hlen j
    rw [pow_add, mul_comm (2 ^ η)] at hl
    have : (laneLo (2 ^ η) e (lo j) + 2 ^ τ') * 2 ^ η =
        laneLo (2 ^ η) e (lo j) * 2 ^ η + 2 ^ τ' * 2 ^ η := by ring
    omega
  exact mixer σ' hσ' hτ' _ _ hb' hlen2

/-- **Grouping columns** (§6.1): summing deviations over groups of at most `f` columns multiplies
the squared norm by at most `f`. With `x = y − ȳ`, the group counts deviate from `f ȳ` by the group
sums of `x` when every group has `f` columns. -/
theorem group_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (grp : ι → κ) {f : ℕ}
    (hf : ∀ G, (univ.filter fun i => grp i = G).card ≤ f) (x : ι → ℝ) :
    ∑ G, (∑ i ∈ univ.filter (fun i => grp i = G), x i) ^ 2 ≤ f * ∑ i, x i ^ 2 := by
  calc ∑ G, (∑ i ∈ univ.filter (fun i => grp i = G), x i) ^ 2
      ≤ ∑ G, ((univ.filter fun i => grp i = G).card : ℝ) *
          ∑ i ∈ univ.filter (fun i => grp i = G), x i ^ 2 :=
        sum_le_sum fun G _ => sq_sum_le_card_mul_sum_sq
    _ ≤ ∑ G, (f : ℝ) * ∑ i ∈ univ.filter (fun i => grp i = G), x i ^ 2 :=
        sum_le_sum fun G _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hf G)
          (sum_nonneg fun i _ => sq_nonneg _)
    _ = f * ∑ i, x i ^ 2 := by
        rw [← mul_sum, sum_fiberwise_of_maps_to (fun i _ => mem_univ (grp i))]

end Routing

end ExplicitMajority
