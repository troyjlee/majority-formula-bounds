import ExplicitMajority.Global.Scales

/-!
# Accumulation of losses within one round

After the minimum of 25 passes stops binding, 2^(2m) ≤ L and log₂ T ≤ 6m².
These estimates suffice to absorb any fixed power of m in the exponent of T, even
in the smaller slack D^c. They also give the two domination premises for routing.
-/

namespace ExplicitMajority.Global.Scale

open Filter Topology

theorem two_le_T (l : ℕ) : 2 ≤ T l :=
  (show 2 ≤ l + 2 by omega).trans (Nat.le_pow_clog (by decide) _)

theorem one_le_D (l : ℕ) : 1 ≤ (D l : ℝ) := by
  have h : 0 < D l := by unfold D; positivity
  exact_mod_cast (show 1 ≤ D l from h)

theorem clog_bound (l : ℕ) : Nat.clog 2 (l + 2) ≤ 6 * m l ^ 2 := by
  have h₁ : l < 2 ^ (Nat.log 2 l + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : Nat.clog 2 (l + 2) ≤ Nat.log 2 l + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ _ (Nat.log 2 l + 1)]
    omega
  have h₃ : Nat.log 2 l < (m l + 1) * (m l + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_of_le (le_max_right _ _))
  have h₄ := m_ge l
  nlinarith

theorem m_power (a : ℕ) : ∀ᶠ l : ℕ in atTop, (2 : ℝ) ^ (a * m l) ≤ l := by
  filter_upwards [(sqrt_atTop.comp log_atTop).eventually (eventually_ge_atTop 25),
    m_atTop.eventually (eventually_ge_atTop a), eventually_ge_atTop 1] with l hl ha h1
  have h : m l * m l ≤ Nat.log 2 l := by
    rw [m, max_eq_right (show 25 ≤ (Nat.log 2 l).sqrt from hl)]
    exact Nat.sqrt_le _
  have hp := (Nat.pow_le_pow_right (show 0 < 2 by decide)
    ((Nat.mul_le_mul_right (m l) ha).trans h)).trans (Nat.pow_log_le_self 2 (by omega))
  exact_mod_cast hp

theorem c_lower (l : ℕ) : (0.01 : ℝ) / 2 ^ m l ≤ c l := by
  have hd : 0 < (2 : ℝ) ^ (m l - 1) - 1 := by linarith [c_denom l]
  apply div_le_div₀ (by linarith [v_bounds.1]) (by linarith [v_bounds.1]) hd
  exact (sub_le_self _ zero_le_one).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

theorem c_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ l : ℕ in atTop, c l ≤ ε := by
  filter_upwards [mc_tendsto.eventually_lt_const he] with l hl
  have h : (1 : ℝ) ≤ m l := by exact_mod_cast (show 1 ≤ m l by have := m_ge l; omega)
  exact (le_mul_of_one_le_left (c_pos l).le h).trans hl.le

theorem loss_exponent (K k : ℕ) :
    ∀ᶠ l : ℕ in atTop, ((Nat.clog 2 (l+2) * (K * m l ^ k) : ℕ) : ℝ) ≤
      ((l + root l : ℕ) : ℝ) * c l := by
  have ht : Tendsto (fun j : ℕ => (6 : ℝ) * K * ((j : ℝ) ^ (2+k) / 2^j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt (2+k)
      (show (1 : ℝ) < 2 by norm_num)).const_mul (6 * (K : ℝ))
  filter_upwards [m_power 2, m_atTop.eventually
    (ht.eventually_lt_const (show (0 : ℝ) < 0.01 by norm_num))] with l hpower hl
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hl
  have hp : (2 : ℝ) ^ m l * 2 ^ m l ≤ (l : ℝ) := by
    rw [← pow_add, ← two_mul]
    exact hpower
  have hlog : (Nat.clog 2 (l + 2) : ℝ) ≤ 6 * (m l : ℝ)^2 := by exact_mod_cast clog_bound l
  push_cast
  calc
    _ ≤ 6 * (m l : ℝ)^2 * (K * (m l : ℝ) ^ k) := by gcongr
    _ = 6 * K * (m l : ℝ) ^ (2+k) := by rw [pow_add]; ring
    _ ≤ 0.01 * 2 ^ m l := hl.le
    _ = (2 ^ m l * 2 ^ m l : ℝ) * (0.01 / 2 ^ m l) := by field_simp
    _ ≤ _ := mul_le_mul (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      (c_lower _) (by positivity) (by positivity)

/-- In particular both cap slack T^(C m²) and the accumulated leaf loss T^(C m³)
are bounded by the power reserved for the last pass. -/
theorem loss_le (K k : ℕ) :
    ∀ᶠ l : ℕ in atTop, (T l : ℝ) ^ (K * m l ^ k) ≤ (D l : ℝ) ^ c l := by
  filter_upwards [loss_exponent K k] with l h
  simp only [T, D, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem loss_subpower (K k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (T l : ℝ) ^ (K * m l ^ k) ≤ (D l : ℝ) ^ ε := by
  filter_upwards [loss_le K k, c_small he] with l hl hc
  exact hl.trans (Real.rpow_le_rpow_of_exponent_le (one_le_D _) hc)

/-- Concrete slack for the signed induction when the per-pass loss is T^(K m). -/
theorem routing_slack (K : ℕ) :
    ∀ᶠ l : ℕ in atTop,
      let Λ := (T l : ℝ) ^ (K * m l)
      let Θ := (T l : ℝ) ^ ((K + 4) * m l ^ 2)
      8 * Λ ^ m l ≤ Θ ∧ 16 * Λ ^ m l ≤ (D l : ℝ) ^ c l := by
  filter_upwards [loss_le (K + 4) 2] with l hl
  have hT : (2 : ℝ) ≤ T l := by exact_mod_cast two_le_T l
  have hm : 1 ≤ m l ^ 2 := Nat.one_le_pow _ _ (by have := m_ge l; omega)
  have h : (16 : ℝ) * ((T l : ℝ) ^ (K * m l)) ^ m l ≤ (T l : ℝ) ^ ((K+4) * m l ^ 2) := by
    calc
      _ ≤ (T l : ℝ) ^ 4 * ((T l : ℝ) ^ (K * m l)) ^ m l := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (show (16 : ℝ) ≤ 2 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hT _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        apply pow_le_pow_right₀ (by linarith)
        rw [add_mul, mul_assoc, ← sq]
        omega
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) (by positivity)).trans h,
    h.trans hl⟩

end ExplicitMajority.Global.Scale
