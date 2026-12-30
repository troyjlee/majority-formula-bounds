import ExplicitMajority.Global.Reader
import ExplicitMajority.Global.Slack

/-!
# Choosing the reader degrees and bounding the weighted multiplier

At arity n, take q₀ = B^20 and q = B T^4. All population sizes use the same two
gates. Above an absolute cutoff the weighted multiplier on a population of size r
is at most r B^123 (T^9)^ceil(log_B r). The constants are deliberately loose.
-/

namespace ExplicitMajority.Global.Reader

open Filter Scale

def params (n : ℕ) : Params where
  B := B n
  h₀ := 20 * L n
  h := L n + 4 * Nat.clog 2 (L n + 2)
  two := B_ge_two n

theorem first_degree (n : ℕ) : 2 ^ (params n).h₀ = (B n)^20 := by
  change 2 ^ (20 * L n) = (2 ^ L n)^20
  rw [mul_comm, pow_mul]

theorem small_degree (n : ℕ) : 2 ^ (params n).h = B n * T (L n) ^ 4 := by
  change 2 ^ (L n + 4 * Nat.clog 2 (L n + 2)) = 2 ^ L n * (2 ^ Nat.clog 2 (L n + 2)) ^ 4
  rw [pow_add, mul_comm 4, pow_mul]

theorem le_T (l : ℕ) : l + 2 ≤ T l := Nat.le_pow_clog (by decide) _

theorem T_atTop : Tendsto T atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop a] with l hl
  exact (hl.trans (Nat.le_add_right _ _)).trans (le_T _)

theorem degrees {n G : ℕ} (hn : 480 ≤ L n) (hg : 0 < G) (hG : G ≤ B n ^ 6) :
    (params n).Degrees G := by
  have hb : (L n : ℝ) + 1 ≤ B n := by
    exact_mod_cast (show L n + 1 ≤ B n from Nat.lt_two_pow_self)
  have ht : (L n : ℝ) + 2 ≤ T (L n) := by exact_mod_cast le_T (L n)
  have hn' : (480 : ℝ) ≤ L n := by exact_mod_cast hn
  have hb' : (480 : ℝ) ≤ B n := by linarith
  have ht' : (480 : ℝ) ≤ T (L n) := by linarith
  have hb0 : 0 < (B n : ℝ) := by linarith
  have hg0 : 0 < (G : ℝ) := by positivity
  refine ⟨hg, ?_, ?_⟩
  · have he : (2 : ℝ) ^ (params n).h₀ = (B n : ℝ)^20 := by exact_mod_cast first_degree n
    have he' : ((params n).h₀ : ℝ) + 1 ≤ 20 * B n := by
      simp only [params, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hg' : (G : ℝ) ≤ (B n : ℝ)^6 := by exact_mod_cast hG
    rw [he, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hbig : (57600 : ℝ) ≤ (B n : ℝ)^6 :=
      (show (57600 : ℝ) ≤ 480^6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hb' _)
    calc
      _ ≤ 4 * (36 * (20 * (B n : ℝ))^2) * ((B n : ℝ)^6)^2 := by gcongr
      _ = 57600 * (B n : ℝ)^14 := by ring
      _ ≤ (B n : ℝ)^6 * (B n : ℝ)^14 := by gcongr
      _ = _ := by ring
  · have he : (2 : ℝ) ^ (params n).h = (B n : ℝ) * (T (L n) : ℝ)^4 := by
      exact_mod_cast small_degree n
    have hc : Nat.clog 2 (L n + 2) ≤ L n + 2 :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have he' : ((params n).h : ℝ) + 1 ≤ 5 * T (L n) := by
      exact_mod_cast (show (params n).h + 1 ≤ 5 * T (L n) by
        simp only [params]
        have := le_T (L n)
        omega)
    have hbig : (230400 : ℝ) ≤ (T (L n) : ℝ)^2 :=
      (show (230400 : ℝ) ≤ 480^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ht' _)
    rw [he]
    change 4 * (36 * (((params n).h : ℝ) + 1)^2) * B n ≤ _
    calc
      _ ≤ 4 * (36 * (5 * (T (L n) : ℝ))^2) * B n := by gcongr
      _ = 230400 * ((B n : ℝ) * T (L n)^2 * (1/8 : ℝ)^2) := by ring
      _ ≤ (T (L n) : ℝ)^2 * ((B n : ℝ) * T (L n)^2 * (1/8 : ℝ)^2) := by gcongr
      _ = _ := by ring

theorem gate_costs :
    ∀ᶠ n : ℕ in atTop, ((params n).first.leaves : ℝ) ≤ (B n : ℝ)^121 ∧
      ((params n).small.leaves : ℝ) ≤ (B n : ℝ)^2 * (T (L n) : ℝ)^9 := by
  obtain ⟨C, hC, he⟩ := leaves_thresholdGate_le
  obtain ⟨A, hA, ha⟩ := gate_quadratic
  have hB : Tendsto (fun n => (B n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp B_atTop
  have hT : Tendsto (fun n => (T (L n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (T_atTop.comp L_atTop)
  filter_upwards [hB.eventually (eventually_ge_atTop C), hT.eventually (eventually_ge_atTop A)]
    with n hc hat
  constructor
  · apply (he _ _).trans
    rw [first_degree, Nat.cast_pow]
    have hb : (1 : ℝ) ≤ B n := by exact_mod_cast (show 1 ≤ B n by have := B_ge_two n; omega)
    have hp := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb (n := 20))
      (show γ ≤ ((6 : ℕ) : ℝ) by push_cast; linarith [gamma_bounds.2])
    rw [Real.rpow_natCast] at hp
    exact (mul_le_mul hc hp (by positivity) (by positivity)).trans_eq (by ring)
  · apply (ha _ _).trans
    rw [small_degree, Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hat (by positivity)).trans_eq (by ring)

theorem pow_clog_le {b r : ℕ} (hb : 1 < b) (hr : 0 < r) : b ^ Nat.clog b r ≤ r * b := by
  by_cases h : 1 < r
  · have ht := Nat.pow_pred_clog_lt_self hb h
    have hm := Nat.mul_le_mul_right b ht.le
    rw [← pow_succ] at hm
    have hp : (Nat.clog b r).pred + 1 = Nat.clog b r :=
      Nat.succ_pred_eq_of_pos (Nat.clog_pos hb h)
    rwa [hp] at hm
  · rw [show r = 1 by omega, Nat.clog_one_right, pow_zero, one_mul]
    omega

noncomputable def price (n r : ℕ) : ℝ :=
  (r : ℝ) * (B n : ℝ)^123 * ((T (L n) : ℝ)^9)^Nat.clog (B n) r

theorem multiplier_le {n : ℕ}
    (hf : ((params n).first.leaves : ℝ) ≤ (B n : ℝ)^121)
    (hs : ((params n).small.leaves : ℝ) ≤ (B n : ℝ)^2 * (T (L n) : ℝ)^9) (r : ℕ) :
    (params n).multiplier r ≤ price n r := by
  by_cases hr : 0 < r
  · rw [Params.multiplier, div_le_iff₀ (by positivity)]
    let t := Nat.clog (B n) r
    have ht : (B n : ℝ)^t ≤ r * (B n : ℝ) := by exact_mod_cast pow_clog_le (B_ge_two n) hr
    calc
      _ ≤ (B n : ℝ)^121 * ((B n : ℝ)^2 * (T (L n) : ℝ)^9)^t := by
        exact mul_le_mul hf (pow_le_pow_left₀ (by positivity) hs t) (by positivity) (by positivity)
      _ = (B n : ℝ)^121 * ((B n : ℝ)^t)^2 * ((T (L n) : ℝ)^9)^t := by
        rw [mul_pow, ← pow_mul, mul_comm 2 t, pow_mul, mul_assoc]
      _ ≤ (B n : ℝ)^121 * (r * (B n : ℝ))^2 * ((T (L n) : ℝ)^9)^t := by gcongr
      _ = _ := by unfold price t; ring
  · simp [show r = 0 by omega, Params.multiplier, price]

/-- Full density-reader interface at the manuscript's degrees, conditional only on
the supplied family of matchings satisfying the walk's spectral hypothesis. -/
theorem reader (σ : ∀ r : ℕ, Graph r) (hs : ∀ r, 0 < r → Mixer.Spectral (σ r)) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G → G ≤ B n ^ 6 →
      IsDensityReader G (price n) ((params n).read σ) := by
  filter_upwards [L_atTop.eventually (eventually_ge_atTop 480), gate_costs] with n hn hc
  intro G hg hG
  have h := (params n).isDensityReader hs (degrees hn hg hG)
  refine ⟨h.accepts, h.rejects, fun r cost => ?_⟩
  exact (h.cost r cost).trans
    (mul_le_mul_of_nonneg_right (multiplier_le hc.1 hc.2 r) (by positivity))

end ExplicitMajority.Global.Reader
