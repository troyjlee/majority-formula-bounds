import ExplicitMajority.Schedule.Exact

/-!
# Dyadic sizes of the finite passes

The executable expressions below represent the exact exponents, including the
correction at the end of the schedule and the decision to split a pass. Rounding
down the binary logarithm loses a factor of at most two.
-/

namespace ExplicitMajority.Schedule.Exact

open Global.Scale Exact.Affine Filter

/-- Rounded binary logarithm of the desired size. -/
def bits (l : ℕ) (p : Affine) := (Affine.mul (l + (root l : ℚ)) p).down
def dyadic (l : ℕ) (p : Affine) : ℕ := 2 ^ bits l p

theorem bits_eq (l : ℕ) (p : Affine) : bits l p = ⌊((l + root l : ℕ) : ℝ) * p.eval⌋₊ := by
  rw [bits, down_eq, eval_mul]
  push_cast
  rfl

theorem bits_mono {p q : Affine} (l : ℕ) (h : p.eval ≤ q.eval) : bits l p ≤ bits l q := by
  rw [bits_eq, bits_eq]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem dyadic_mono {p q : Affine} (l : ℕ) (h : p.eval ≤ q.eval) :
    dyadic l p ≤ dyadic l q := Nat.pow_le_pow_right (by decide) (bits_mono l h)

theorem dyadic_pos (l : ℕ) (p : Affine) : 1 ≤ dyadic l p :=
  Nat.one_le_pow _ _ (by decide)

private theorem scale_eq (l : ℕ) (x : ℝ) :
    (D l : ℝ)^x = (2:ℝ)^(((l + root l : ℕ) : ℝ) * x) := by
  rw [Real.rpow_natCast_mul (by norm_num)]
  simp [D]

theorem dyadic_ge (l : ℕ) (p : Affine) : (D l : ℝ)^p.eval / 2 ≤ dyadic l p := by
  rw [div_le_iff₀ (by norm_num), dyadic, bits_eq, scale_eq,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_succ, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_succ]
  exact (Nat.lt_floor_add_one _).le

theorem dyadic_le (l : ℕ) {p : Affine} (h : 0 ≤ p.eval) : (dyadic l p : ℝ) ≤ (D l : ℝ)^p.eval := by
  rw [dyadic, bits_eq, scale_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

def corr (l : ℕ) := Affine.coeff (0.13559352 / ((2:ℚ)^(m l-1) - 1))

def widthExp (l i : ℕ) :=
  (if i = 1 then unit else Affine.coeff (u i)) -
    Affine.mul (1 - ((2:ℚ)^(i-2))⁻¹) (corr l)

def cutExp (l i : ℕ) := widthExp l i - widthExp l (i+2)
def capExp (l i : ℕ) := Affine.mul 2 (widthExp l i - widthExp l (i+1))
def gainExp (l j : ℕ) :=
  (widthExp l (j+2) - widthExp l (j+3) - Affine.mul 16 (corr l)).clip

def split (l j : ℕ) := decide (j%2 = 1 ∧ j+3 ≤ m l) && (gainExp l j).pos

def mainExp (l i : ℕ) := if split l i then cutExp l i - gainExp l i else cutExp l i

def secondExp (l i : ℕ) := if split l (i-1) then
  widthExp l (i+1) + gainExp l (i-1) + corr l else capExp l i

def copyExp (l : ℕ) := Affine.coeff 0.02500466 + Affine.mul 4 (corr l)
def baseExp (l : ℕ) := unit - Affine.coeff 2 - corr l
def shrinkExp (i : ℕ) := Affine.coeff (drop i)

@[simp] theorem corr_eval (l : ℕ) : (corr l).eval = c l := by
  rw [corr, eval_coeff, c]
  push_cast
  ring

@[simp] theorem width_eval (l i : ℕ) : (widthExp l i).eval = U l i := by
  simp only [widthExp, U, limitU, eval_sub, eval_mul, corr_eval]
  push_cast
  split <;> simp

@[simp] theorem cut_eval (l i : ℕ) : (cutExp l i).eval = W l i := by simp [cutExp, W]
@[simp] theorem cap_eval (l i : ℕ) : (capExp l i).eval = cap l i := by simp [capExp, cap]
@[simp] theorem gain_eval (l j : ℕ) : (gainExp l j).eval = gain l j := by
  simp [gainExp, gain]

@[simp] theorem split_iff (l j : ℕ) : split l j = true ↔ splitPass l j := by
  simp [split, splitPass, and_assoc]

@[simp] theorem main_eval (l i : ℕ) : (mainExp l i).eval = Wmain l i := by
  simp only [mainExp, split_iff, Wmain]
  split <;> simp

@[simp] theorem second_eval (l i : ℕ) : (secondExp l i).eval = companionCap l i := by
  simp only [secondExp, split_iff, companionCap]
  split <;> simp

@[simp] theorem copy_eval (l : ℕ) : (copyExp l).eval = tau + 4 * c l := by
  simp [copyExp, tau, mul_comm]

@[simp] theorem base_eval (l : ℕ) : (baseExp l).eval = 1 - 2*v - c l := by
  simp [baseExp, mul_comm]

@[simp] theorem shrink_eval (i : ℕ) : (shrinkExp i).eval = delta i := by
  simp [shrinkExp, delta]

/-- The dyadic number of copies per baseline, prior to the B-fold amplification. -/
def copies (l : ℕ) := dyadic l (copyExp l)

theorem copies_bound (l : ℕ) :
    (D l : ℝ)^(tau + 4*c l) / 2 ≤ copies l ∧ (copies l : ℝ) ≤ (D l : ℝ)^(tau + 4*c l) := by
  have hp : 0 ≤ (copyExp l).eval := by rw [copy_eval]; linarith [tau_pos, c_pos l]
  simpa [copies] using And.intro (dyadic_ge l (copyExp l)) (dyadic_le l hp)

theorem copies_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, (copies (L n) : ℝ) ≤ (D (L n) : ℝ)^(tau + η) := by
  filter_upwards [L_atTop.eventually (mc_tendsto.eventually (gt_mem_nhds
    (show (0:ℝ) < η by exact hη)))] with n hn
  apply (copies_bound _).2.trans
  apply Real.rpow_le_rpow_of_exponent_le (one_le_D _)
  have hm : 4 ≤ (m (L n) : ℝ) := by exact_mod_cast (show 4 ≤ m (L n) by have := m_ge (L n); omega)
  have h := mul_le_mul_of_nonneg_right hm (c_pos (L n)).le
  exact add_le_add le_rfl (h.trans (le_of_lt hn))

end ExplicitMajority.Schedule.Exact
