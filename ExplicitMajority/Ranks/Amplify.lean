import ExplicitMajority.Ranks.Valiant

/-!
# Lemma 3: amplification

`Valiant.levels` counts the amplification steps for a gap `δ` and `N` inputs, and `amplify` is
Lemma 3 of the manuscript. See `Ranks/Valiant.lean` for the outline of the proof.
-/

namespace ExplicitMajority

namespace Valiant

/-! ### The four phase estimates around the fixed point `1 - q` -/

section Phases

variable {q : ℝ}

theorem mapsU (hq : q ^ 2 + q = 1) (hq0 : 0 < q) (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ q) :
    0 ≤ valiantMap (1 - q + d) - (1 - q) ∧ valiantMap (1 - q + d) - (1 - q) ≤ q := by
  have hq2 := q_lt hq hq0
  have a := vm_mono (by linarith : 0 ≤ 1 - q) (by linarith : 1 - q ≤ 1 - q + d) (by linarith)
  have b := vm_le_one (by linarith : 0 ≤ 1 - q + d) (by linarith)
  rw [vm_fixed hq] at a
  constructor <;> linarith

theorem monoU (hq0 : 0 < q) (hq2 : q < 0.6181) (d d' : ℝ) (h0 : 0 ≤ d) (h : d ≤ d')
    (h1 : d' ≤ q) : valiantMap (1 - q + d) - (1 - q) ≤ valiantMap (1 - q + d') - (1 - q) := by
  have := vm_mono (by linarith : 0 ≤ 1 - q + d) (by linarith : 1 - q + d ≤ 1 - q + d')
    (by linarith)
  linarith

theorem mapsL (hq : q ^ 2 + q = 1) (hq0 : 0 < q) (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1 - q) :
    0 ≤ (1 - q) - valiantMap (1 - q - d) ∧ (1 - q) - valiantMap (1 - q - d) ≤ 1 - q := by
  have hq2 := q_lt hq hq0
  have a := vm_mono (by linarith : 0 ≤ 1 - q - d) (by linarith : 1 - q - d ≤ 1 - q)
    (by linarith)
  have b := vm_nonneg (1 - q - d)
  rw [vm_fixed hq] at a
  constructor <;> linarith

theorem monoL (hq0 : 0 < q) (d d' : ℝ) (h0 : 0 ≤ d) (h : d ≤ d') (h1 : d' ≤ 1 - q) :
    (1 - q) - valiantMap (1 - q - d) ≤ (1 - q) - valiantMap (1 - q - d') := by
  have := vm_mono (by linarith : 0 ≤ 1 - q - d') (by linarith : 1 - q - d' ≤ 1 - q - d)
    (by linarith)
  linarith

/-- Phase 1 above the fixed point. -/
theorem phase1_upper (hq : q ^ 2 + q = 1) (hq0 : 0 < q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ℓ : ℕ} (hℓ : 1 / 4 < (4 * q ^ 2) ^ ℓ * δ) :
    1 - q + 1 / 40 ≤ valiantMap^[ℓ] (1 - q + δ / 8) := by
  have hq1 := q_gt hq hq0
  have hq2 := q_lt hq hq0
  have := phaseA (fun d => valiantMap (1 - q + d) - (1 - q)) (4 * q ^ 2) q (by nlinarith)
    (mapsU hq hq0) (monoU hq0 hq2) (fun d h0 h1 => vm_upper_ge hq hq0 h0 h1)
    (η := δ / 8) (by positivity) (by linarith) (n := ℓ) (by linarith)
  rw [iterate_upper] at this
  linarith

/-- Phase 1 below the fixed point. -/
theorem phase1_lower (hq : q ^ 2 + q = 1) (hq0 : 0 < q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ℓ : ℕ} (hℓ : 1 / 4 < (4 * q ^ 2) ^ ℓ * δ) :
    valiantMap^[ℓ] (1 - q - δ / 8) ≤ 1 - q - 1 / 40 := by
  have hq1 := q_gt hq hq0
  have hq2 := q_lt hq hq0
  have := phaseA (fun d => (1 - q) - valiantMap (1 - q - d)) (4 * q ^ 2) (1 - q) (by nlinarith)
    (mapsL hq hq0) (monoL hq0) (fun d h0 h1 => vm_lower_ge hq hq0 h0 h1)
    (η := δ / 8) (by positivity) (by linarith) (n := ℓ) (by linarith)
  rw [iterate_lower] at this
  linarith

/-- Phase 2 above the fixed point: 22 steps from distance `1/40` reach `7/8`. -/
theorem phase2_upper (hq : q ^ 2 + q = 1) (hq0 : 0 < q) :
    7 / 8 ≤ valiantMap^[22] (1 - q + 1 / 40) := by
  have hq1 := q_gt hq hq0
  have hq2 := q_lt hq hq0
  have grow := fun d (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2) => vm_upper_grow hq hq0 h0 h1
  have hmaps : ∀ d, 1 / 40 ≤ d → d ≤ q → 1 / 40 ≤ valiantMap (1 - q + d) - (1 - q) ∧
      valiantMap (1 - q + d) - (1 - q) ≤ q := by
    intro d h0 h1
    have a := monoU hq0 hq2 (1 / 40) d (by norm_num) h0 h1
    have b := grow (1 / 40) (by norm_num) (by norm_num)
    exact ⟨by linarith, (mapsU hq hq0 d (by linarith) h1).2⟩
  have hstay : ∀ d, q - 1 / 8 ≤ d → d ≤ q → q - 1 / 8 ≤ valiantMap (1 - q + d) - (1 - q) := by
    intro d h0 h1
    have a := monoU hq0 hq2 (q - 1 / 8) d (by linarith) h0 h1
    have b := grow (q - 1 / 8) (by linarith) (by linarith)
    linarith
  have hn : q - 1 / 8 ≤ (23 / 20 : ℝ) ^ 22 * (1 / 40) := by
    have : (1 / 2 : ℝ) ≤ (23 / 20 : ℝ) ^ 22 * (1 / 40) := by norm_num
    linarith
  have := phaseB (fun d => valiantMap (1 - q + d) - (1 - q)) (23 / 20) (1 / 40) (q - 1 / 8) q
    (by norm_num) hmaps (fun d h0 h1 => grow d (by linarith) (by linarith)) hstay
    (d := 1 / 40) le_rfl (by linarith) hn
  rw [iterate_upper] at this
  linarith

/-- Phase 2 below the fixed point: 22 steps from distance `1/40` reach `1/8`. -/
theorem phase2_lower (hq : q ^ 2 + q = 1) (hq0 : 0 < q) :
    valiantMap^[22] (1 - q - 1 / 40) ≤ 1 / 8 := by
  have hq1 := q_gt hq hq0
  have hq2 := q_lt hq hq0
  have grow := fun d (h0 : 0 ≤ d) (h1 : d ≤ 13 / 50) => vm_lower_grow hq hq0 h0 h1
  have hmaps : ∀ d, 1 / 40 ≤ d → d ≤ 1 - q → 1 / 40 ≤ (1 - q) - valiantMap (1 - q - d) ∧
      (1 - q) - valiantMap (1 - q - d) ≤ 1 - q := by
    intro d h0 h1
    have a := monoL hq0 (1 / 40) d (by norm_num) h0 h1
    have b := grow (1 / 40) (by norm_num) (by norm_num)
    exact ⟨by linarith, (mapsL hq hq0 d (by linarith) h1).2⟩
  have hstay : ∀ d, (1 - q) - 1 / 8 ≤ d → d ≤ 1 - q →
      (1 - q) - 1 / 8 ≤ (1 - q) - valiantMap (1 - q - d) := by
    intro d h0 h1
    have a := monoL hq0 ((1 - q) - 1 / 8) d (by linarith) h0 h1
    have b := grow ((1 - q) - 1 / 8) (by linarith) (by linarith)
    linarith
  have hn : (1 - q) - 1 / 8 ≤ (6 / 5 : ℝ) ^ 22 * (1 / 40) := by
    have : (1 / 2 : ℝ) ≤ (6 / 5 : ℝ) ^ 22 * (1 / 40) := by norm_num
    linarith
  have := phaseB (fun d => (1 - q) - valiantMap (1 - q - d)) (6 / 5) (1 / 40) ((1 - q) - 1 / 8)
    (1 - q) (by norm_num) hmaps (fun d h0 h1 => grow d (by linarith) (by linarith)) hstay
    (d := 1 / 40) le_rfl (by linarith) hn
  rw [iterate_lower] at this
  linarith

end Phases

/-! ### Counting the steps -/

/-- `q = (√5 - 1)/2` satisfies `q² + q = 1`. -/
theorem sqrt5_q : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 = 1 ∧
    0 < (Real.sqrt 5 - 1) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  constructor
  · nlinarith
  · linarith

/-- `κ^(γ-2) = 4` for `κ = (√5 - 1)²`. -/
theorem kappa_pow_rpow (m : ℕ) : (((Real.sqrt 5 - 1) ^ 2) ^ m) ^ (γ - 2) = 4 ^ m := by
  obtain ⟨hq, hq0⟩ := sqrt5_q
  have hq1 := q_gt hq hq0
  have h2q : 1 < Real.sqrt 5 - 1 := by linarith
  have hlog : 0 < Real.log (Real.sqrt 5 - 1) := Real.log_pos h2q
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 - 1 := by linarith
  have hrpow : (Real.sqrt 5 - 1) ^ (γ - 2) = 2 := by
    rw [show γ - 2 = Real.log 2 / Real.log (Real.sqrt 5 - 1) by ring,
      Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlog.ne', Real.exp_log two_pos]
  calc (((Real.sqrt 5 - 1) ^ 2) ^ m) ^ (γ - 2) = ((Real.sqrt 5 - 1) ^ (γ - 2)) ^ (2 * m) := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0,
          ← Real.rpow_mul h0]
        congr 1
        ring
    _ = 4 ^ m := by
        rw [hrpow, pow_mul]
        norm_num

theorem gamma_sub_two_pos : 0 < γ - 2 := by
  obtain ⟨hq, hq0⟩ := sqrt5_q
  have hq1 := q_gt hq hq0
  rw [show γ - 2 = Real.log 2 / Real.log (Real.sqrt 5 - 1) by ring]
  exact div_pos (Real.log_pos one_lt_two) (Real.log_pos (by linarith))

/-- The number of phase-1 steps: `κ^ℓ δ > 1/4` with `4^ℓ ≤ 4 δ^(-(γ-2))`. -/
theorem exists_count1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ℓ : ℕ, 1 / 4 < ((Real.sqrt 5 - 1) ^ 2) ^ ℓ * δ ∧ (4 : ℝ) ^ ℓ ≤ 4 * δ ^ (-(γ - 2)) := by
  classical
  obtain ⟨hq, hq0⟩ := sqrt5_q
  have hq1 := q_gt hq hq0
  have hκ1 : 1 < (Real.sqrt 5 - 1) ^ 2 := by nlinarith
  have hγ0 := gamma_sub_two_pos
  have hexA : ∃ ℓ : ℕ, 1 / 4 < ((Real.sqrt 5 - 1) ^ 2) ^ ℓ * δ := by
    obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (1 / (4 * δ)) hκ1
    refine ⟨ℓ, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hℓ
    linarith
  refine ⟨Nat.find hexA, Nat.find_spec hexA, ?_⟩
  have hge1 : 1 ≤ δ ^ (-(γ - 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
  rcases Nat.eq_zero_or_pos (Nat.find hexA) with h0 | hpos
  · rw [h0, pow_zero]
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hexA = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hmin : ¬ (1 / 4 < ((Real.sqrt 5 - 1) ^ 2) ^ m * δ) := Nat.find_min hexA (by omega)
    have hle : ((Real.sqrt 5 - 1) ^ 2) ^ m ≤ δ⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hδ0]
      linarith [not_lt.mp hmin]
    have h4m : (4 : ℝ) ^ m ≤ δ ^ (-(γ - 2)) := by
      rw [← kappa_pow_rpow m, Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
      exact Real.rpow_le_rpow (by positivity) hle hγ0.le
    rw [hm, pow_succ]
    linarith

/-- The number of squaring steps: `N < 2^(2^k)` with `4^k ≤ 9 (1 + log N)²`. -/
theorem exists_count3 (N : ℕ) :
    ∃ k : ℕ, N < 2 ^ (2 ^ k) ∧ (4 : ℝ) ^ k ≤ 9 * (1 + Real.log N) ^ 2 := by
  classical
  have hexC : ∃ k : ℕ, N < 2 ^ (2 ^ k) :=
    ⟨N, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)⟩
  refine ⟨Nat.find hexC, Nat.find_spec hexC, ?_⟩
  have hlogN := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (Nat.find hexC) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hexC = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hmin : ¬ N < 2 ^ (2 ^ m) := Nat.find_min hexC (by omega)
    have hle : 2 ^ (2 ^ m) ≤ N := not_lt.mp hmin
    have hlog2 : (2 : ℝ) ^ m * Real.log 2 ≤ Real.log N := by
      have h1 : ((2 ^ (2 ^ m) : ℕ) : ℝ) ≤ N := by exact_mod_cast hle
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h2
    have hl2 := Real.log_two_gt_d9
    have h2m0 : (0 : ℝ) ≤ 2 ^ m := by positivity
    have h2m : (2 : ℝ) ^ m ≤ 1.4428 * Real.log N := by nlinarith
    have h4m : (4 : ℝ) ^ (m + 1) = 4 * ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, pow_succ, mul_comm (4 : ℝ), mul_comm m 2, pow_mul]
      norm_num
    rw [hm, h4m]
    nlinarith [pow_le_pow_left₀ h2m0 h2m 2]

/-- **Counting the steps.** For a gap `0 < δ ≤ 1` and `N` inputs, `n` amplification steps take
every probability at least `p∘ + δ/8` to within `ε` of `1` and every probability at most
`p∘ - δ/8` to within `ε` of `0`, where `p∘ = (3 - √5)/2` and `N ε ≤ 1/4`. They use
`4^n ≤ 9 · 4^23 · δ^(-(γ-2)) (1 + log N)²` copies of the seed. -/
theorem levels (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    ∃ (n : ℕ) (ε : ℝ), 0 ≤ ε ∧ (N : ℝ) * ε ≤ 1 / 4 ∧
      (4 : ℝ) ^ n ≤ 9 * 4 ^ 23 * δ ^ (-(γ - 2)) * (1 + Real.log N) ^ 2 ∧
      (∀ p, (3 - Real.sqrt 5) / 2 + δ / 8 ≤ p → p ≤ 1 → 1 - valiantMap^[n] p ≤ ε) ∧
      (∀ p, 0 ≤ p → p ≤ (3 - Real.sqrt 5) / 2 - δ / 8 → valiantMap^[n] p ≤ ε) := by
  obtain ⟨hq, hq0⟩ := sqrt5_q
  have hq2 := q_lt hq hq0
  have hpc : (3 - Real.sqrt 5) / 2 = 1 - (Real.sqrt 5 - 1) / 2 := by ring
  have hκ : (Real.sqrt 5 - 1) ^ 2 = 4 * ((Real.sqrt 5 - 1) / 2) ^ 2 := by ring
  obtain ⟨ℓ, hℓ, hℓpow⟩ := exists_count1 hδ0 hδ1
  rw [hκ] at hℓ
  obtain ⟨k, hk, hkpow⟩ := exists_count3 N
  have A_up := phase1_upper hq hq0 hδ0 hδ1 hℓ
  have A_lo := phase1_lower hq hq0 hδ0 hδ1 hℓ
  have B_up := phase2_upper hq hq0
  have B_lo := phase2_lower hq hq0
  rw [hpc]
  set q := (Real.sqrt 5 - 1) / 2
  set ε : ℝ := (1 / 2) ^ (2 ^ k) / 4 with hεdef
  have hNε : (N : ℝ) * ε ≤ 1 / 4 := by
    have h1 : (N : ℝ) < 2 ^ (2 ^ k) := by exact_mod_cast hk
    have h2 : (N : ℝ) * (1 / 2) ^ (2 ^ k) ≤ 1 := by
      rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_one (by positivity)]
      exact h1.le
    rw [hεdef]
    linarith
  refine ⟨k + (22 + ℓ), ε, by positivity, hNε, ?_, ?_, ?_⟩
  · rw [pow_add, pow_add]
    calc (4 : ℝ) ^ k * (4 ^ 22 * 4 ^ ℓ) ≤
          (9 * (1 + Real.log N) ^ 2) * (4 ^ 22 * (4 * δ ^ (-(γ - 2)))) :=
          mul_le_mul hkpow (mul_le_mul_of_nonneg_left hℓpow (by positivity))
            (by positivity) (by positivity)
      _ = 9 * 4 ^ 23 * δ ^ (-(γ - 2)) * (1 + Real.log N) ^ 2 := by ring
  · intro p hp hp1
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    have h1 : 1 - q + 1 / 40 ≤ valiantMap^[ℓ] p :=
      A_up.trans (iterate_mono (by linarith) hp hp1 ℓ)
    have hm1 := iterate_mem (by linarith : (0 : ℝ) ≤ p) hp1 ℓ
    have h2 : 7 / 8 ≤ valiantMap^[22] (valiantMap^[ℓ] p) :=
      B_up.trans (iterate_mono (by linarith) h1 hm1.2 22)
    have hm2 := iterate_mem hm1.1 hm1.2 22
    have h3 := one_sub_iterate_le_sq hm2.1 hm2.2 k
    have h4 : (4 * (1 - valiantMap^[22] (valiantMap^[ℓ] p))) ^ 2 ^ k ≤ (1 / 2) ^ 2 ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [hεdef]
    linarith
  · intro p hp0 hp
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    have hp1 : p ≤ 1 := by linarith
    have h1 : valiantMap^[ℓ] p ≤ 1 - q - 1 / 40 :=
      (iterate_mono hp0 hp (by linarith) ℓ).trans A_lo
    have hm1 := iterate_mem hp0 hp1 ℓ
    have h2 : valiantMap^[22] (valiantMap^[ℓ] p) ≤ 1 / 8 :=
      (iterate_mono hm1.1 h1 (by linarith) 22).trans B_lo
    have hm2 := iterate_mem hm1.1 hm1.2 22
    have h3 := iterate_le_sq hm2.1 hm2.2 k
    have h4 : (4 * valiantMap^[22] (valiantMap^[ℓ] p)) ^ 2 ^ k ≤ (1 / 2) ^ 2 ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [hεdef]
    linarith

end Valiant

open RandFormula

/-- **Lemma 3 (Amplification, Valiant).** Let `R` be a random formula whose formulas have at most
`s` leaves. Suppose it accepts every input of `Acc` with probability at least `pp` and every input
of `Rej` with probability at most `pm < pp`. Then some formula accepts all of `Acc`, rejects all of
`Rej`, and has at most `C s δ^(-(γ-2)) (1 + log N)²` leaves, where `δ = pp - pm` and
`N = |Acc| + |Rej|`. The constant `C` is absolute. -/
theorem amplify : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} (R : RandFormula α) (s : ℕ) (pm pp : ℝ)
    (Acc Rej : Finset (α → Bool)), (∀ i, (R.F i).leaves ≤ s) → pm < pp →
    (∀ x ∈ Acc, pp ≤ R.prob x) → (∀ x ∈ Rej, R.prob x ≤ pm) →
    ∃ F : Formula α, (∀ x ∈ Acc, F.eval x = true) ∧ (∀ x ∈ Rej, F.eval x = false) ∧
      (F.leaves : ℝ) ≤
        C * s * (pp - pm) ^ (-(γ - 2)) * (1 + Real.log (Acc.card + Rej.card)) ^ 2 := by
  refine ⟨9 * 4 ^ 23, by positivity, ?_⟩
  intro α R s pm pp Acc Rej hs hlt hacc hrej
  have hδ0 : 0 < pp - pm := sub_pos.mpr hlt
  have hRHS : (0 : ℝ) ≤ 9 * 4 ^ 23 * s * (pp - pm) ^ (-(γ - 2)) *
      (1 + Real.log (Acc.card + Rej.card)) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ0.le _)) (sq_nonneg _)
  rcases Acc.eq_empty_or_nonempty with hA | ⟨xa, hxa⟩
  · refine ⟨.const false, by simp [hA], fun _ _ => rfl, ?_⟩
    simpa using hRHS
  rcases Rej.eq_empty_or_nonempty with hR | ⟨xr, hxr⟩
  · refine ⟨.const true, fun _ _ => rfl, by simp [hR], ?_⟩
    simpa using hRHS
  have hpp1 : pp ≤ 1 := (hacc xa hxa).trans (R.prob_le_one xa)
  have hpm0 : 0 ≤ pm := (R.prob_nonneg xr).trans (hrej xr hxr)
  have hδ1 : pp - pm ≤ 1 := by linarith
  obtain ⟨n, ε, hε0, hNε, hpow, hup, hlo⟩ :=
    Valiant.levels (pp - pm) hδ0 hδ1 (Acc.card + Rej.card)
  -- Mix the seed with constants so that the endpoints become `p∘ ± δ/8`.
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs1 : 2.2 < Real.sqrt 5 := by nlinarith
  have hs2 : Real.sqrt 5 < 2.3 := by nlinarith
  set pc : ℝ := (3 - Real.sqrt 5) / 2 with hpc
  set b : ℝ := pc - (pm + pp) / 8 with hb
  have hb0 : 0 ≤ b := by
    rw [hb, hpc]
    linarith
  have hab : 1 / 4 + b ≤ 1 := by
    rw [hb, hpc]
    linarith
  set R₀ := R.mix (1 / 4) b (by norm_num) hb0 hab
  set R₁ := R₀.ampIter n
  have hprob : ∀ x, R₁.prob x = valiantMap^[n] (1 / 4 * R.prob x + b) := fun x => by
    rw [prob_ampIter, prob_mix]
  have hsum : ∑ x ∈ Acc, (1 - R₁.prob x) + ∑ x ∈ Rej, R₁.prob x < 1 := by
    have h1 : ∀ x ∈ Acc, 1 - R₁.prob x ≤ ε := by
      intro x hx
      rw [hprob]
      apply hup
      · have := hacc x hx
        rw [hb]
        linarith
      · have := R.prob_le_one x
        have := hacc x hx
        rw [hb, hpc]
        linarith
    have h2 : ∀ x ∈ Rej, R₁.prob x ≤ ε := by
      intro x hx
      rw [hprob]
      apply hlo
      · have := R.prob_nonneg x
        linarith
      · have := hrej x hx
        rw [hb]
        linarith
    calc ∑ x ∈ Acc, (1 - R₁.prob x) + ∑ x ∈ Rej, R₁.prob x
        ≤ Acc.card • ε + Rej.card • ε :=
          add_le_add (Finset.sum_le_card_nsmul _ _ _ h1) (Finset.sum_le_card_nsmul _ _ _ h2)
      _ = ((Acc.card + Rej.card : ℕ) : ℝ) * ε := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 1 / 4 := hNε
      _ < 1 := by norm_num
  obtain ⟨i, hiA, hiR⟩ := R₁.exists_correct Acc Rej hsum
  refine ⟨R₁.F i, hiA, hiR, ?_⟩
  have hl : (R₁.F i).leaves ≤ 4 ^ n * s :=
    leaves_ampIter (leaves_mix hs (1 / 4) b (by norm_num) hb0 hab) n i
  have hl' : ((R₁.F i).leaves : ℝ) ≤ 4 ^ n * s := by exact_mod_cast hl
  have hN : ((Acc.card + Rej.card : ℕ) : ℝ) = (Acc.card : ℝ) + Rej.card := by push_cast; ring
  rw [hN] at hpow
  calc ((R₁.F i).leaves : ℝ) ≤ 4 ^ n * s := hl'
    _ ≤ (9 * 4 ^ 23 * (pp - pm) ^ (-(γ - 2)) * (1 + Real.log (Acc.card + Rej.card)) ^ 2) * s :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg s)
    _ = 9 * 4 ^ 23 * s * (pp - pm) ^ (-(γ - 2)) * (1 + Real.log (Acc.card + Rej.card)) ^ 2 := by
        ring

end ExplicitMajority
