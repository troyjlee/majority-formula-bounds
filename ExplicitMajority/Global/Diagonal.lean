import ExplicitMajority.Global.Slack
import ExplicitMajority.Global.Construction
import ExplicitMajority.Printer.Polynomial

/-!
# From one-round estimates to one uniform exponent

This is the diagonal step of the proof of Theorem 1. The same family of wirings is
used for every ε. We charge copying and the population of the final readout separately,
including the overshoot of the least number of rounds. Below a fixed cutoff we use
the exact elementary construction.
-/

namespace ExplicitMajority.Global

open Filter Scale

theorem Params.pow_rounds_le (P : Params) {n : ℕ} (hn : 1 ≤ n) :
    P.B ^ P.rounds n ≤ n * P.B := by
  cases h : P.rounds n with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos hn (by have := P.two_le_B; omega)
  | succ t =>
    have hcap := P.cap_lt_of_lt_rounds (show t < P.rounds n by omega)
    have ht : P.B ^ t ≤ P.cap t := Nat.le_mul_of_pos_left _ P.one_le_P₀
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (ht.trans hcap.le)

/-- Finite, unrounded accounting. The three powers of B come from the initial
population, copying and the readout. Both of the latter contribute a power of d. -/
theorem Construction.leaves_of_charges {P : Params} (K : Construction P)
    {n : ℕ} (j : Fin n) {κ μ : ℝ} {ρ : K.Lay → ℝ}
    (hc : K.CostBound κ μ ρ) (hμ : 0 ≤ μ) (hρ : ∀ l, 0 ≤ ρ l)
    {δ : ℝ} (hd : (P.d : ℝ) ≤ (P.B : ℝ) ^ (tau + δ))
    (hpre : μ ≤ (P.B : ℝ) ^ (preCopy + δ))
    (hend : ρ (K.finalLay n) * κ * P.P₀ ≤
      (n : ℝ) ^ δ * ((P.B : ℝ) * P.d) ^ P.rounds n) :
    ((K.build n j).leaves : ℝ) ≤
      (n : ℝ) ^ δ * ((P.B : ℝ) ^ P.rounds n) ^ (alpha + 3*δ) := by
  let t := P.rounds n
  let b := (P.B : ℝ)
  let d := (P.d : ℝ)
  have hb : 0 < b := by
    have h := P.two_le_B
    unfold b
    positivity
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have h := K.leaves_build_le hc hμ hρ n j
  simp only [Params.cap, Nat.cast_mul, Nat.cast_pow] at h
  apply h.trans
  calc
    _ = (ρ (K.finalLay n) * κ * P.P₀) * ((b * d * μ) ^ t * b ^ t) := by
      unfold t b d
      ring
    _ ≤ ((n : ℝ) ^ δ * (b * d) ^ t) * ((b * d * μ) ^ t * b ^ t) :=
      mul_le_mul_of_nonneg_right hend (by positivity)
    _ = (n : ℝ) ^ δ * (b ^ 3 * d ^ 2 * μ) ^ t := by
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ (n : ℝ) ^ δ * (b ^ 3 * (b ^ (tau + δ)) ^ 2 * b ^ (preCopy + δ)) ^ t := by
      gcongr
    _ = _ := by
      have he : b ^ 3 * (b ^ (tau + δ)) ^ 2 * b ^ (preCopy + δ) =
          b ^ (alpha + 3*δ) := by
        rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_natCast b 3,
          ← Real.rpow_add hb, ← Real.rpow_add hb]
        congr 1
        unfold alpha
        push_cast
        ring
      rw [he, ← Real.rpow_mul_natCast hb.le, mul_comm (alpha + 3*δ),
        Real.rpow_natCast_mul hb.le]

/-- One wiring per arity. Only correctness above the fixed cutoff is required. -/
structure Family where
  cutoff : ℕ
  params : ℕ → Params
  wire : (n : ℕ) → Construction (params n)
  base : ∀ n ≥ cutoff, (params n).B = B n
  sound : ∀ n ≥ cutoff, (wire n).Sound

namespace Family

variable (F : Family)

def build : Builder := fun n j =>
  if F.cutoff ≤ n then (F.wire n).build n j else naiveBuilder n j

theorem correct : Correct F.build := by
  intro n j x
  unfold build
  split
  · rename_i hn
    exact (F.wire n).correct (F.sound n hn) n j x
  · exact naiveBuilder_correct n j x

/-- Local estimates before taking limits. The final inequality includes the initial
height, initialization cost and readout. Its population factor equals d^t B^t. -/
def Charges (n C : ℕ) (η : ℝ) : Prop :=
  let K := F.wire n
  let P := F.params n
  let l := L n
  ∃ (κ μ : ℝ) (ρ : K.Lay → ℝ),
    K.CostBound κ μ ρ ∧ 0 ≤ μ ∧ (∀ s, 0 ≤ ρ s) ∧
    (P.d : ℝ) ≤ (D l : ℝ) ^ (tau + η) ∧
    μ ≤ (D l : ℝ) ^ (preCopy + C * ((m l : ℝ) * c l) + η) * (T l : ℝ) ^ (C * m l ^ 3) ∧
    ρ (K.finalLay n) * κ * P.P₀ ≤ ((P.B : ℝ) ^ C * (n : ℝ) ^ η) *
      ((P.B : ℝ) * P.d) ^ P.rounds n

def LocalBounds : Prop := ∃ C, ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, F.Charges n C η

private theorem D_to_B {n : ℕ} {δ η a : ℝ} (ha : 0 ≤ a) (hal : a ≤ 13)
    (hd : (D (L n) : ℝ) ≤ ((2 : ℝ) ^ L n) ^ (1 + η))
    (he : 0 < η) (he1 : η ≤ 1) (hδ : 40*η ≤ δ) :
    (D (L n) : ℝ) ^ (a + 3*η) ≤ (B n : ℝ) ^ (a + δ) := by
  have hb : (1 : ℝ) ≤ B n := by exact_mod_cast (show 1 ≤ B n by have := B_ge_two n; omega)
  have hd' : (D (L n) : ℝ) ≤ (B n : ℝ) ^ (1 + η) := by simpa [B] using hd
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hd' (by positivity : 0 ≤ a + 3*η)).trans
  rw [← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hb
  nlinarith

private theorem small_power (C : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (B n : ℝ) ^ C ≤ (n : ℝ) ^ η := by
  filter_upwards [search_subpolynomial 1 C (Nat.cast_nonneg C) he] with n hn
  rw [pow_one] at hn
  have hb : 0 < (B n : ℝ) := by have := B_ge_two n; positivity
  rw [← Real.exp_log (pow_pos hb C), Real.log_pow]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_self hb.le)
    (Nat.cast_nonneg _))).trans hn

theorem leafExponent (h : F.LocalBounds) : LeafExponent F.build alpha := by
  intro ε hε
  obtain ⟨C, hC⟩ := h
  let δ := min 1 (ε/20)
  let η := δ / 40
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε/20 := min_le_right _ _
  have he : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1 := by unfold η; linarith
  have heδ : 40*η ≤ δ := by unfold η; linarith
  have hmc : Tendsto (fun l => (C : ℝ) * ((m l : ℝ) * c l)) atTop (nhds 0) := by
    simpa only [mul_zero] using mc_tendsto.const_mul (C : ℝ)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop F.cutoff, eventually_ge_atTop 1, hC η he,
    L_atTop.eventually (hmc.eventually_lt_const he), L_atTop.eventually (loss_subpower C 3 he),
    L_atTop.eventually (D_le_rpow he), B_subpolynomial hδ, small_power C he]
    with n hn hn1 hch hm hT hD hB hp
  intro j
  let P := F.params n
  have hb : P.B = B n := F.base n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := by positivity
  have hD1 := one_le_D (L n)
  have hD0 : 0 < (D (L n) : ℝ) := lt_of_lt_of_le zero_lt_one hD1
  obtain ⟨κ, μ, ρ, hc, hμ, hρ, hd, hmultip, hend⟩ := hch
  have hu := alpha_bounds.2
  unfold alpha at hu
  have ht := tau_pos
  have hpre := preCopy_pos
  have hd' : (P.d : ℝ) ≤ (P.B : ℝ) ^ (tau + δ) := by
    rw [hb]
    exact hd.trans ((Real.rpow_le_rpow_of_exponent_le hD1 (by linarith :
      tau + η ≤ tau + 3*η)).trans (D_to_B ht.le (by linarith) hD he he1 heδ))
  have hμ' : μ ≤ (P.B : ℝ) ^ (preCopy + δ) := by
    rw [hb]
    apply hmultip.trans
    apply (mul_le_mul_of_nonneg_left hT (by positivity)).trans
    rw [← Real.rpow_add hD0]
    apply le_trans _ (D_to_B hpre.le (by linarith) hD he he1 heδ)
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have hlast : ρ ((F.wire n).finalLay n) * κ * P.P₀ ≤
      (n : ℝ) ^ δ * ((P.B : ℝ) * P.d) ^ P.rounds n := by
    apply hend.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (F.params n).B = B n from hb]
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have hround : (P.B : ℝ) ^ P.rounds n ≤ (n : ℝ) ^ (1 + δ) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    have h0 : (P.B : ℝ) ^ P.rounds n ≤ (n : ℝ) * P.B := by exact_mod_cast P.pow_rounds_le hn1
    apply h0.trans
    rw [hb]
    exact mul_le_mul_of_nonneg_left hB hn0.le
  rw [build, ite_eq_left hn]
  apply ((F.wire n).leaves_of_charges j hc hμ hρ hd' hμ' hlast).trans
  have ha := alpha_bounds
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hround
    (show 0 ≤ alpha + 3 * δ by linarith)) (Real.rpow_nonneg hn0.le δ)).trans
  rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  apply Real.rpow_le_rpow_of_exponent_le hn'
  nlinarith

/-- Conditional assembly. All hypotheses concern the local construction and its
circuit generator. Neither an output-size assumption nor a tree printer is required. -/
theorem explicit_of_local (h : F.LocalBounds) (hp : Printer.PolyCircuit F.build) :
    ∃ build : Builder, Correct build ∧ LeafExponent build alpha ∧ PolyPrinter build :=
  ⟨F.build, F.correct, F.leafExponent h, hp.polyPrinter (F.leafExponent h)⟩

end Family

end ExplicitMajority.Global
