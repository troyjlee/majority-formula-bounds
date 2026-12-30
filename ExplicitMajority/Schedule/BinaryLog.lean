import ExplicitMajority.Global.Exponent

/-!
# Rational bounds on logarithms by repeated squaring

At each step normalize n² by 2^floor(log₂ n). Rounding the quotient down or
up gives certified lower and upper bounds. The argument never requires a
numerical implementation of real exponentiation.
-/

namespace ExplicitMajority.Schedule.BinaryLog

open Real

/-- The result is in units of 2^(-t) bits. The upper bound deliberately rounds
an integral quotient up by one as well. -/
def estimate (up : Bool) : ℕ → ℕ → ℕ
  | 0, n => n.log2 + up.toNat
  | t+1, n =>
    let k := n.log2
    let y := n*n / 2^k + up.toNat
    estimate up t y + 2^t * k

theorem bounds (t n : ℕ) (hn : 0 < n) :
    (estimate false t n : ℝ) * log 2 ≤ 2^t * log n ∧
      (2:ℝ)^t * log n ≤ (estimate true t n : ℝ) * log 2 := by
  induction t generalizing n with
  | zero =>
    have h₁ := log_le_log (show (0:ℝ) < 2^n.log2 by positivity)
      (show (2:ℝ)^n.log2 ≤ n by exact_mod_cast Nat.log2_self_le hn.ne')
    have h₂ := log_le_log (show (0:ℝ) < n by positivity)
      (show (n:ℝ) ≤ 2^(n.log2+1) by exact_mod_cast Nat.lt_log2_self.le)
    rw [log_pow] at h₁ h₂
    simpa [estimate] using And.intro h₁ h₂
  | succ t ih =>
    let k := n.log2
    let y := n*n / 2^k
    have h₂ : 0 < 2^k := by positivity
    have hy : 0 < y := Nat.div_pos ((Nat.log2_self_le hn.ne').trans
      (Nat.le_mul_of_pos_right _ hn)) h₂
    have hl : y * 2^k ≤ n*n := Nat.div_mul_le_self _ _
    have hu : n*n ≤ (y+1) * 2^k := ((Nat.div_lt_iff_lt_mul h₂).mp (show n*n/2^k < y+1 by
      exact Nat.lt_succ_self _)).le
    have hlo := log_le_log (show 0 < (y:ℝ) * 2^k by positivity)
      (show (y:ℝ) * 2^k ≤ n*n by exact_mod_cast hl)
    have hup := log_le_log (show 0 < (n:ℝ) * n by positivity)
      (show (n:ℝ) * n ≤ ((y+1 : ℕ):ℝ) * 2^k by exact_mod_cast hu)
    rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity)]
      at hlo
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
      at hup
    constructor
    · change ((estimate false t y + 2^t*k : ℕ) : ℝ) * log 2 ≤ _
      push_cast
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℝ) ≤ 2^t), (ih y hy).1]
    · change _ ≤ ((estimate true t (y+1) + 2^t*k : ℕ) : ℝ) * log 2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      linarith [mul_le_mul_of_nonneg_left hup (by positivity : (0:ℝ) ≤ 2^t),
        (ih (y+1) (by omega)).2]

def precision : ℕ := 60
def unit : ℕ := 2^precision
def approx (up : Bool) (n : ℕ) : ℚ := (estimate up precision n : ℚ) / unit - precision

theorem unit_pos : 0 < unit := by unfold unit; positivity

theorem scaled (n : ℕ) (hn : 0 < n) :
    (approx false n : ℝ) * log 2 ≤ log ((n:ℝ) / unit) ∧
      log ((n:ℝ) / unit) ≤ (approx true n : ℝ) * log 2 := by
  have h := bounds precision n hn
  simp only [approx, unit, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Nat.cast_pow,
    Nat.cast_ofNat, log_div (by positivity : (n:ℝ) ≠ 0) (by positivity :
      (2:ℝ)^precision ≠ 0), log_pow]
  constructor <;> field_simp <;> push_cast <;> linarith

def lo (n : ℕ) := approx false (n * unit)
def hi (n : ℕ) := approx true (n * unit)

theorem integer (n : ℕ) (hn : 0 < n) :
    (lo n : ℝ) * log 2 ≤ log n ∧ log n ≤ (hi n : ℝ) * log 2 := by
  have hu := unit_pos
  have h := scaled (n * unit) (by positivity)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)] at h
  exact h

end ExplicitMajority.Schedule.BinaryLog
