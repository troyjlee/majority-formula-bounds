import ExplicitMajority.Global.Diagonal
import ExplicitMajority.Global.ReaderCost

/-!
# Cost of the final population

The gap condition alone bounds the number of retained wires. The local amplification
estimate then gives a polynomial bound on that population and makes the accumulated
readout loss subpolynomial. No bound on the number of discarded wires is needed here.
-/

namespace ExplicitMajority.Global

open Filter Scale

theorem Scale.T_ninth {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (T (L n) : ℝ)^9 ≤ (B n : ℝ)^ε := by
  filter_upwards [L_atTop.eventually (loss_subpower 9 0 (half_pos he)),
    L_atTop.eventually (D_le_rpow one_pos)] with n ht hd
  rw [pow_zero, mul_one] at ht
  apply ht.trans
  have hd' : (D (L n) : ℝ) ≤ (B n : ℝ) ^ ((1 : ℝ) + 1) := by simpa [B] using hd
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hd' (half_pos he).le).trans
  rw [← Real.rpow_mul (by positivity), show (1+1)*(ε/2) = ε by ring]

theorem Scale.d_le {n : ℕ} {η : ℝ} (hη : η ≤ 1)
    (hD : (D (L n) : ℝ) ≤ ((2 : ℝ) ^ L n) ^ ((1 : ℝ) + 1))
    {d : ℕ} (hd : (d : ℝ) ≤ (D (L n) : ℝ) ^ (tau + η)) : d ≤ B n ^ 4 := by
  have ht : tau ≤ 1 := by unfold tau; linarith [v_bounds.2]
  have he : (D (L n) : ℝ) ≤ (B n : ℝ)^2 := by
    rw [show (1 : ℝ)+1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hD
    simpa [B] using hD
  have h := hd.trans (Real.rpow_le_rpow_of_exponent_le (one_le_D _)
    (show tau + η ≤ ((2 : ℕ) : ℝ) by push_cast; linarith))
  rw [Real.rpow_natCast] at h
  have h' : (d : ℝ) ≤ (B n : ℝ)^4 := h.trans
    ((pow_le_pow_left₀ (by positivity) he 2).trans_eq (by ring))
  exact_mod_cast h'

theorem Params.population_le {P : Params} {n r : ℕ} (hn : 1 ≤ n) (hb : P.B ≤ n)
    (hd : P.d ≤ P.B ^ 4) (hr : r ≤ P.B ^ 6 * (P.B * P.d) ^ P.rounds n) :
    r ≤ n ^ 16 := by
  have ht : P.B ^ P.rounds n ≤ n ^ 2 := (P.pow_rounds_le hn).trans
    ((Nat.mul_le_mul_left n hb).trans_eq (sq n).symm)
  have he : P.B * P.d ≤ P.B ^ 5 :=
    (Nat.mul_le_mul_left P.B hd).trans_eq (pow_succ' _ _).symm
  calc
    _ ≤ P.B ^ 6 * (P.B * P.d) ^ P.rounds n := hr
    _ ≤ n ^ 6 * (P.B ^ 5) ^ P.rounds n := by gcongr
    _ = n ^ 6 * (P.B ^ P.rounds n) ^ 5 := by rw [← pow_mul, mul_comm 5, pow_mul]
    _ ≤ n ^ 6 * (n ^ 2) ^ 5 := by gcongr
    _ = _ := by ring

theorem Reader.price_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ n^16 →
      price n r ≤ r * (B n : ℝ)^123 * (n : ℝ)^η := by
  filter_upwards [T_ninth (show 0 < η/17 by positivity), B_le_log_log] with n ht hb
  intro r hr hr'
  have hb' : B n ≤ n := hb.trans ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _))
  have he : B n ^ Nat.clog (B n) r ≤ n^17 := calc
    _ ≤ r * B n := pow_clog_le (B_ge_two n) hr
    _ ≤ n^16 * n := Nat.mul_le_mul hr' hb'
    _ = _ := (pow_succ _ _).symm
  unfold price
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) ht _).trans
  rw [← Real.rpow_mul_natCast (by positivity), mul_comm (η/17),
    Real.rpow_natCast_mul (by positivity)]
  apply (Real.rpow_le_rpow (by positivity)
    (show (B n : ℝ)^Nat.clog (B n) r ≤ (n : ℝ)^17 by exact_mod_cast he)
    (show 0 ≤ η/17 by positivity)).trans
  rw [← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [show (17 : ℝ) * (η/17) = η by ring]

/-- The readout times initialization has exactly the population factor required
by the global diagonal argument. -/
theorem Construction.end_charge {P : Params} (K : Construction P) (hs : K.Sound)
    {n keep C : ℕ} (hn : 1 ≤ n) (hb : P.B = B n) (hb' : P.B ≤ n) (hd : P.d ≤ P.B^4)
    (hg : ReadoutGeometry (B n ^ 6) (K.high (K.finalLay n))
      (K.baselines (K.finalLay n)) keep)
    {κ η : ℝ} (hk : 0 ≤ κ) (hi : κ * P.P₀ ≤ (P.B : ℝ)^C)
    (hp : ∀ r : ℕ, 0 < r → r ≤ n^16 →
      Reader.price n r ≤ r * (B n : ℝ)^123 * (n : ℝ)^η) :
    Reader.price n (keep + K.baselines (K.finalLay n)) * κ * P.P₀ ≤
      ((P.B : ℝ) ^ (C + 129) * (n : ℝ)^η) * ((P.B : ℝ) * P.d) ^ P.rounds n := by
  let r := keep + K.baselines (K.finalLay n)
  have hrp : 0 < r := Nat.add_pos_right _ hg.pos
  have hr : r ≤ P.B ^ 6 * (P.B * P.d) ^ P.rounds n := by
    have h := hg.gap
    rw [← hb] at h
    have eq : (P.B * P.d) ^ P.rounds n = K.baselines (K.finalLay n) := by
      rw [K.baselines_finalLay hs, mul_pow, mul_comm]
    rw [eq]
    unfold r
    omega
  have hr' : (r : ℝ) ≤ (P.B : ℝ)^6 * ((P.B : ℝ) * P.d) ^ P.rounds n := by
    exact_mod_cast hr
  have hcost := hp r hrp (Params.population_le hn hb' hd hr)
  rw [← hb] at hcost
  rw [mul_assoc _ κ]
  apply (mul_le_mul hcost hi (by positivity) (by positivity)).trans
  calc
    _ ≤ ((P.B : ℝ)^6 * ((P.B : ℝ) * P.d) ^ P.rounds n * P.B^123 * (n : ℝ)^η) *
        (P.B : ℝ)^C := by gcongr
    _ = _ := by rw [pow_add]; ring

end ExplicitMajority.Global
