import GeneralMajority.Live

/-! # Choice of powers

For 0 < q ≤ 1 the gain is q^m. Using q for the small losses in the
interpolation and moment estimates keeps every power integral. -/

namespace Strong
open Majority Majority.SmallFormulas Complexity
noncomputable section

def order (m : ℕ) := 2*m+3
def r (m : ℕ) := 2*(order m+1)
theorem r_pos (m : ℕ) : 0 < r m := by unfold r; omega

structure Scale (m : ℕ) where
  q : ℝ
  pos : 0 < q
  le : q ≤ 1
  small : C₀ * q^m ≤ 1
  tiny : 2*C₁ * q^m ≤ 1

namespace Scale
variable {m : ℕ} (P : Scale m) {p : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
def a := P.q^m
def η := (P.a*P.q)^2
def θ := 1 / (P.η^2 * P.q)
def W := 1 / (P.η^4 * P.q)
def γ := P.η * P.q / P.W
def τ := P.γ^6*P.q^24
def δ := P.γ * P.τ
def count := 1/(P.γ*P.δ)
def price := 65536*P.η*P.count
def l₀ (p : ℝ) := P.γ^2/p^2
def s₂ (p : ℝ) := 1/(P.η*p)^2
def l₂ (p : ℝ) := P.W/p^2
def V (p : ℝ) (F : DeMorganFormula ι) := mass (P.l₀ p) F - mass (P.l₂ p) F
def U (p : ℝ) (F : DeMorganFormula ι) :=
  massAbove (P.l₀ p) (P.l₂ p) F - massAbove (P.s₂ p) (P.l₂ p) F

theorem a_pos : 0 < P.a := pow_pos P.pos _
theorem a_le : P.a ≤ 1 := pow_le_one₀ P.pos.le P.le
theorem η_pos : 0 < P.η := pow_pos (mul_pos P.a_pos P.pos) _
theorem η_le_a : P.η ≤ P.a := by
  have h := mul_le_of_le_one_right P.a_pos.le P.le
  exact (pow_le_of_le_one (mul_pos P.a_pos P.pos).le (h.trans P.a_le) two_ne_zero).trans h
theorem η_le : P.η ≤ 1 := P.η_le_a.trans P.a_le
theorem θ_pos : 0 < P.θ := one_div_pos.mpr (mul_pos (pow_pos P.η_pos _) P.pos)
theorem θ_one : 1 ≤ P.θ := (one_le_div (mul_pos (pow_pos P.η_pos _) P.pos)).mpr
  (mul_le_one₀ (pow_le_one₀ P.η_pos.le P.η_le) P.pos.le P.le)
theorem W_pos : 0 < P.W := one_div_pos.mpr (mul_pos (pow_pos P.η_pos _) P.pos)
theorem W_eq : P.θ / P.η = P.η * P.W := by
  have := P.η_pos; have := P.pos; unfold θ W; field_simp
theorem ηW : 1 ≤ P.η * P.W := by
  rw [← P.W_eq]
  exact (one_le_div P.η_pos).mpr (P.η_le.trans P.θ_one)
theorem W_one : 1 ≤ P.W := P.ηW.trans (mul_le_of_le_one_left P.W_pos.le P.η_le)
theorem γ_pos : 0 < P.γ := div_pos (mul_pos P.η_pos P.pos) P.W_pos
theorem γW : P.γ * P.W = P.η * P.q := div_mul_cancel₀ _ P.W_pos.ne'
theorem γ_le : P.γ ≤ P.η := (div_le_self (mul_pos P.η_pos P.pos).le P.W_one).trans
  (mul_le_of_le_one_right P.η_pos.le P.le)
theorem γ_one : P.γ ≤ 1 := P.γ_le.trans P.η_le
theorem γ_small : C₁*(2*P.γ) ≤ 1 := by
  rw [← mul_assoc,mul_comm C₁]
  exact (mul_le_mul_of_nonneg_left (P.γ_le.trans P.η_le_a)
    (mul_nonneg zero_le_two C₁_pos.le)).trans P.tiny
theorem γ_pow : P.γ = P.q^(10*m+12) := by
  have := P.η_pos; have := P.pos
  rw [γ,W,div_div_eq_mul_div,div_one,η,a,pow_add,pow_mul']
  ring
theorem γ_tiny : P.γ^2 ≤ P.a^10 := by
  rw [P.γ_pow,a,← pow_mul,← pow_mul]
  exact pow_le_pow_of_le_one P.pos.le P.le (by omega)
theorem τ_pos : 0 < P.τ := mul_pos (pow_pos P.γ_pos _) (pow_pos P.pos _)
theorem δ_pos : 0 < P.δ := mul_pos P.γ_pos P.τ_pos
theorem δ_le : P.δ ≤ P.γ^3 := by
  rw [δ,τ,← mul_assoc,← pow_succ']
  exact (mul_le_of_le_one_right (pow_pos P.γ_pos _).le (pow_le_one₀ P.pos.le P.le)).trans
    (pow_le_pow_of_le_one P.γ_pos.le P.γ_one (by norm_num))
theorem δ_one : P.δ ≤ 1 := P.δ_le.trans (pow_le_one₀ P.γ_pos.le P.γ_one)
theorem budget : P.τ^order m * P.γ^2 ≤ P.γ^(6*(order m+1)) := by
  rw [τ,mul_pow,← pow_mul,mul_assoc, Nat.mul_add,mul_one,pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_pos P.γ_pos _).le
  rw [← pow_mul,P.γ_pow,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_of_le_one P.pos.le P.le (by unfold order; omega)
theorem r_budget : P.q^(r m-1) ≤ P.η := by
  rw [η,a,← pow_succ,← pow_mul]
  exact pow_le_pow_of_le_one P.pos.le P.le (by unfold r order; omega)
theorem count_pos : 0 < P.count := one_div_pos.mpr (mul_pos P.γ_pos P.δ_pos)
theorem count_one : 1 ≤ P.η * P.count := by
  rw [count,← mul_div_assoc,mul_one]
  exact (one_le_div (mul_pos P.γ_pos P.δ_pos)).mpr
    ((mul_le_of_le_one_right P.γ_pos.le P.δ_one).trans P.γ_le)
theorem price_pos : 0 < P.price := mul_pos (mul_pos (by norm_num) P.η_pos) P.count_pos
theorem count_eq : P.count = 1/P.q^(80*m+120) := by
  rw [count,δ,τ,P.γ_pow,← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 2 <;> omega
theorem bands : P.l₀ p ≤ P.l₂ p := div_le_div_of_nonneg_right
  ((pow_le_one₀ P.γ_pos.le P.γ_one).trans P.W_one) (sq_nonneg _)
theorem levels : P.l₀ p ≤ P.s₂ p := by
  rw [l₀,s₂,mul_pow,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((pow_le_one₀ P.γ_pos.le P.γ_one).trans
    ((one_le_div (pow_pos P.η_pos _)).mpr (pow_le_one₀ P.η_pos.le P.η_le))) (sq_nonneg p)
theorem V_nonneg (p : ℝ) (F : DeMorganFormula ι) : 0 ≤ P.V p F := sub_nonneg.mpr (mass_anti F P.bands)
end Scale
end
end Strong
