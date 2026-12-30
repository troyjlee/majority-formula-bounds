import ExplicitMajority.Global.Exponent
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The diagonal choice of scales

The integer formulas implement the dyadic choices in Section 5. The maximum with 1
keeps the base at least two on the finite initial range. The proof of the local
search bound uses the stronger inequality B ≤ floor(log₂ floor(log₂ n)).
-/

namespace ExplicitMajority.Global.Scale

open Filter Topology

def L (n : ℕ) := max 1 (Nat.log 2 (Nat.log 2 (Nat.log 2 n)) / 4)
def B (n : ℕ) := 2 ^ L n
def root (l : ℕ) := (l - 1).sqrt + 1
def D (l : ℕ) := 2 ^ (l + root l)
def m (l : ℕ) := max 25 (Nat.log 2 l).sqrt
def T (l : ℕ) := 2 ^ Nat.clog 2 (l + 2)

/-- Numerator after the five special passes, divided by the geometric sum. -/
noncomputable def c (l : ℕ) : ℝ := 0.13559352 * v / ((2 : ℝ) ^ (m l - 1) - 1)

theorem log_atTop : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k*k)] with n hn
  exact Nat.le_sqrt.mpr hn

theorem L_atTop : Tendsto L atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [((log_atTop.comp log_atTop).comp log_atTop).eventually
    (eventually_ge_atTop (4*k))] with n hn
  simp only [Function.comp_apply] at hn
  unfold L
  omega

theorem B_atTop : Tendsto B atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).comp L_atTop

theorem m_atTop : Tendsto m atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [(sqrt_atTop.comp log_atTop).eventually (eventually_ge_atTop k)] with n hn
  exact le_max_of_le_right hn

theorem B_ge_two (n : ℕ) : 2 ≤ B n := by
  simpa only [pow_one, B] using Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show 1 ≤ L n from le_max_left _ _)

theorem B_le_log_log : ∀ᶠ n : ℕ in atTop, B n ≤ Nat.log 2 (Nat.log 2 n) := by
  filter_upwards [(log_atTop.comp log_atTop).eventually (eventually_ge_atTop 2)] with n hn
  simp only [Function.comp_apply] at hn
  have h := Nat.le_log_of_pow_le (x := 1) (show 1 < 2 by decide) hn
  exact (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show L n ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 n)) by unfold L; omega)).trans
      (Nat.pow_log_le_self _ (by omega))

/-- Any fixed exponential-in-polynomial gate search is subpolynomial in the arity.
The exponent and prefactor in the search cost are fixed before choosing the cutoff. -/
theorem search_subpolynomial (k : ℕ) (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (C * (B n : ℝ) ^ k) ≤ (n : ℝ) ^ ε := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun x : ℕ => C * ((x : ℝ) ^ k / 2 ^ x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt k
      (show (1 : ℝ) < 2 by norm_num)).const_mul C
  filter_upwards [B_le_log_log, eventually_ge_atTop 2, (log_atTop.comp log_atTop).eventually
    (ht.eventually_lt_const (mul_pos he h2))] with n hB hn hx
  let x := Nat.log 2 (Nat.log 2 n)
  change C * ((x : ℝ) ^ k / 2 ^ x) < ε * Real.log 2 at hx
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hx
  have hlog : 0 < Nat.log 2 n := Nat.le_log_of_pow_le (x := 1) (by decide) hn
  have hx' : (2 : ℝ) ^ x ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hlog.ne'
  have hn' : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hln := Real.log_le_log (by positivity) hn'
  rw [Real.log_pow] at hln
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  calc
    _ ≤ C * (x : ℝ) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hB : (B n : ℝ) ≤ x) _) hC
    _ ≤ ε * Real.log 2 * 2 ^ x := hx.le
    _ ≤ ε * Real.log 2 * Nat.log 2 n := mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = (Nat.log 2 n * Real.log 2) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hln he.le

theorem B_subpolynomial {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤ (n : ℝ) ^ ε := by
  filter_upwards [search_subpolynomial 1 1 zero_le_one he] with n hn
  simp only [one_mul, pow_one] at hn
  linarith [Real.add_one_le_exp (B n : ℝ)]

theorem root_le (l : ℕ) : root l ≤ l.sqrt + 1 := by
  exact Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.sub_le _ _))

theorem root_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (root l : ℝ) ≤ ε * l := by
  have h : Tendsto (fun l : ℕ => (l.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sqrt_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (2/ε)),
    sqrt_atTop.eventually (eventually_ge_atTop 1)] with l hl hs
  rw [div_le_iff₀ he] at hl
  have hsq : (l.sqrt : ℝ) * l.sqrt ≤ l := by exact_mod_cast Nat.sqrt_le l
  calc
    _ ≤ (l.sqrt : ℝ) + 1 := by exact_mod_cast root_le l
    _ ≤ 2 * l.sqrt := by linarith [show (1 : ℝ) ≤ l.sqrt by exact_mod_cast hs]
    _ ≤ ((l.sqrt : ℝ) * ε) * l.sqrt := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = ε * (l.sqrt * (l.sqrt : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq he.le

theorem logD_ratio :
    Tendsto (fun l : ℕ => Real.log (D l) / Real.log ((2 : ℝ) ^ l)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [root_small (half_pos he), eventually_ge_atTop 1] with l hl hp
  have hlp : 0 < (l : ℝ) := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eq : Real.log (D l) / Real.log ((2 : ℝ) ^ l) = 1 + (root l : ℝ)/l := by
    simp only [D, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add]
    field_simp
  rw [eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((div_le_iff₀ hlp).mpr hl) (half_lt_self he)

theorem D_le_rpow {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (D l : ℝ) ≤ ((2 : ℝ) ^ l) ^ (1 + ε) := by
  filter_upwards [root_small he] with l hl
  simp only [D, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, Nat.cast_add, ← Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem m_ge (l : ℕ) : 25 ≤ m l := le_max_left _ _

theorem c_denom (l : ℕ) : 1 ≤ (2 : ℝ) ^ (m l - 1) - 1 := by
  have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
    (show 1 ≤ m l - 1 by have := m_ge l; omega)
  norm_num at h
  linarith

theorem c_pos (l : ℕ) : 0 < c l := by
  have hv : 0 < v := by linarith [v_bounds.1]
  exact div_pos (by positivity) (by linarith [c_denom l])

theorem mc_tendsto : Tendsto (fun l : ℕ => (m l : ℝ) * c l) atTop (𝓝 0) := by
  have h : Tendsto (fun l : ℕ => (m l : ℝ) / (2 : ℝ) ^ m l) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)).comp m_atTop
  have h' := h.const_mul 4
  rw [mul_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
  · intro l
    exact mul_nonneg (Nat.cast_nonneg _) (c_pos _).le
  intro l
  have hd := c_denom l
  have he : (2 : ℝ) ^ m l = 2 * 2 ^ (m l - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ m l by have := m_ge l; omega)]
  have ho : 0.13559352 * v ≤ 1 := by linarith [v_bounds.2]
  simp only [c]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
  calc
    _ ≤ (m l : ℝ) * 1 * 2 ^ m l := by gcongr
    _ ≤ _ := by
      have hq : (2 : ℝ) ^ m l ≤ 4 * (2 ^ (m l - 1) - 1) := by linarith
      linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (m l))]

end ExplicitMajority.Global.Scale
