import ExplicitMajority.Ranks.SearchCount
import ExplicitMajority.Ranks.Gates

/-!
# Search bounds for all three local gate families

The exponent eight here is a coarse integer envelope used solely to count
candidates. The leaf analysis of the round uses the sharper rank prices.
-/

namespace ExplicitMajority.Search

open Formula Filter Global.Scale

theorem signed_envelope : ∃ C : ℝ, 0 < C ∧ ∀ Q K : ℕ, ∀ t : ℤ, K ≤ Q →
    1 - (K : ℤ) ≤ t → t ≤ K → ((signedRankGate Q K t).leaves : ℝ) ≤ C * Q ^ 8 := by
  obtain ⟨C, hC, h⟩ := exists_signedRank
  refine ⟨4*C, by positivity, fun Q K t hK hl hr => ?_⟩
  obtain ⟨f,hf,hfl⟩ := h Q K t hK hl hr
  have hh : (signedRankGate Q K t).leaves ≤ f.leaves := leaves_smallestFormula_le _ _ _ _ hf
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hq : (K : ℝ) ≤ Q := by exact_mod_cast hK
  have hg : (K : ℝ) ^ (γ - 1) ≤ (Q : ℝ)^5 := by
    apply (Real.rpow_le_rpow_of_exponent_le hk (show γ - 1 ≤ (5 : ℕ) by
      push_cast; linarith [gamma_bounds.2])).trans
    rw [Real.rpow_natCast]
    gcongr
  have hm : Real.log (2 * Q) ^ 2 ≤ (2 * (Q : ℝ))^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_self (by positivity)) _
  apply (Nat.cast_le.mpr hh).trans (hfl.trans _)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hm
    (sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

private theorem envelope (k : ℕ) (C : ℝ) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q s : ℕ, Q ≤ B n ^ k → (s : ℝ) ≤ C * (Q : ℝ)^a →
      2*Q ≤ B n ^ (1 + k*(a+1)) ∧ s ≤ B n ^ (1 + k*(a+1)) := by
  filter_upwards [B_atTop.eventually (eventually_ge_atTop ⌈C⌉₊)] with n hn
  intro Q s hQ hs
  have hB := B_ge_two n
  have hu : (C : ℝ) ≤ B n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [pow_add, pow_one, pow_mul, pow_succ]
  have hb : 1 ≤ B n ^ k := Nat.one_le_pow _ _ (by omega)
  have ha := Nat.one_le_pow a _ hb
  constructor
  · exact Nat.mul_le_mul hB (hQ.trans (Nat.le_mul_of_pos_left _ ha))
  · have hc : (s : ℝ) ≤ B n * (Q : ℝ)^a := hs.trans (by gcongr)
    have hs' : s ≤ B n * Q ^ a := by exact_mod_cast hc
    exact hs'.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hQ a).trans
      (Nat.le_mul_of_pos_right _ hb)))

theorem threshold_volume (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Q θ : ℕ, Q ≤ B n ^ k →
      (volume (List.finRange Q) (thresholdGate Q θ).leaves : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := leaves_thresholdGate_le
  filter_upwards [envelope k C 6, volume_subpolynomial (1+k*(6+1)) he] with n hn hv
  intro Q θ hQ
  have hγ : (Q : ℝ)^γ ≤ (Q : ℝ)^6 := by
    by_cases hz : Q = 0
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith [gamma_bounds.1])]
      positivity
    have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (show γ ≤ ((6 : ℕ) : ℝ) by
      push_cast; linarith [gamma_bounds.2])
  obtain ⟨h1,h2⟩ := hn _ _ hQ ((h Q θ).trans (mul_le_mul_of_nonneg_left hγ hC.le))
  exact hv _ _ (by rw [List.length_finRange]; omega) h2

theorem signed_volume (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Q K : ℕ, ∀ t : ℤ, Q ≤ B n ^ k → K ≤ Q →
      1 - (K : ℤ) ≤ t → t ≤ K →
      (volume (colVars Q) (signedRankGate Q K t).leaves : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨C,_,h⟩ := signed_envelope
  filter_upwards [envelope k C 8, volume_subpolynomial (1+k*(8+1)) he] with n hn hv
  intro Q K t hQ hK hl hr
  obtain ⟨h1,h2⟩ := hn _ _ hQ (h Q K t hK hl hr)
  exact hv _ _ (by simpa [colVars, two_mul] using h1) h2

theorem gap_volume (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, ∀ hQ : 0 < Q, Q ≤ B n ^ k →
      (volume (List.finRange Q) (Global.Reader.gate Q hQ).leaves : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨C,_,h⟩ := Global.Reader.gate_quadratic
  filter_upwards [envelope k C 2, volume_subpolynomial (1+k*(2+1)) he] with n hn hv
  intro Q hQ hq
  obtain ⟨h1,h2⟩ := hn _ _ hq (h Q hQ)
  exact hv _ _ (by rw [List.length_finRange]; omega) h2

end ExplicitMajority.Search
