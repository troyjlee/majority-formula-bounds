import ExplicitMajority.Schedule.Finite

/-!
# Finite-pass perturbations of the limiting arrivals

All bounds include the truncated last savings. There are no sampled lengths in
this argument. A step loses at most 32c in the arrival, including the change in
the forward cut and in the price per rank.
-/

namespace ExplicitMajority.Schedule

open Global.Scale

noncomputable section

def limitCap (i : ℕ) := 2 * (limitU i - limitU (i+1))
def limitW (i : ℕ) := limitU i - limitU (i+2)
def limitGain (i : ℕ) : ℝ := v * saving i
def E (l i : ℕ) := if splitPass l i then gain l i else 0

theorem limitU_eq (i : ℕ) (hi : 2 ≤ i) : limitU i = v * u i :=
  ite_eq_right (by omega)

theorem limitU_pos (i : ℕ) (hi : 2 ≤ i) : 0 < limitU i := by
  rw [limitU_eq i hi]
  exact mul_pos v_pos (by exact_mod_cast u_pos i hi)

theorem limitU_decreases (i : ℕ) (hi : 2 ≤ i) : limitU (i+1) ≤ limitU i := by
  linarith [limitU_step i hi, limitU_pos i hi, delta_nonneg i]

theorem limitU_after (l i : ℕ) (hi : m l ≤ i) : limitU i ≤ 2 * c l := by
  have hm := m_ge l
  induction i, hi using Nat.le_induction with
  | base => linarith [(U_close l (m l)).2, U_penultimate l]
  | succ i hi ih => exact (limitU_decreases i (by omega)).trans ih

theorem limitGain_odd (i : ℕ) (hi : i%2 = 1) :
    limitGain i = limitU (i+2) - limitU (i+3) := by
  rw [limitGain, saving, ite_eq_right (by omega), limitU_eq _ (by omega), limitU_eq _ (by omega)]
  push_cast
  ring

theorem gain_close (l i : ℕ) : 0 ≤ limitGain i - E l i ∧ limitGain i - E l i ≤ 17 * c l := by
  have hc := c_pos l
  by_cases ho : i % 2 = 1
  · rw [limitGain_odd i ho, E]
    have h := U_close l (i+2)
    have h' := U_close l (i+3)
    have he := limitU_decreases (i+2) (by omega)
    split
    · rename_i hsplit
      obtain ⟨_, _, hp⟩ := hsplit
      unfold gain at hp ⊢
      rw [max_eq_left (by simp only [lt_max_iff, lt_self_iff_false, or_false] at hp; exact hp.le)]
      constructor <;> linarith
    · rename_i hsplit
      by_cases hm : i+3 ≤ m l
      · have hp : gain l i ≤ 0 := le_of_not_gt fun hpos => hsplit ⟨ho, hm, hpos⟩
        have := (le_max_left _ _).trans hp
        constructor <;> linarith
      · have hsmall := limitU_after l (i+2) (by omega)
        constructor <;> linarith [limitU_pos (i+3) (by omega)]
  · have h : ¬splitPass l i := fun h => ho h.1
    simp [E, h, limitGain, saving, show i%2 = 0 by omega, hc.le]

theorem cap_close (l i : ℕ) : |cap l i - limitCap i| ≤ 2 * c l := by
  rw [cap, limitCap, abs_le]
  constructor <;> linarith [U_close l i, U_close l (i+1)]

theorem W_close (l i : ℕ) : |W l i - limitW i| ≤ c l := by
  rw [W, limitW, abs_le]
  constructor <;> linarith [U_close l i, U_close l (i+2)]

def limitArrival (i : ℕ) := if i = 1 then 0 else preCopy + v * (arrival i).value

def P (l : ℕ) : ℕ → ℝ
  | 0 | 1 => 0
  | i+2 => P l (i+1) + (γ - 1) * cap l (i+1) + W l (i+1) - E l (i+1)

theorem P_step (l i : ℕ) (hi : 1 ≤ i) :
    P l (i+1) = P l i + (γ - 1) * cap l i + W l i - E l i := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a+1 := ⟨i-1, by omega⟩
  rfl

theorem limitCap_eq (i : ℕ) (hi : 2 ≤ i) : limitCap i = v * length i := by
  rw [limitCap, limitU_eq _ hi, limitU_eq _ (by omega), length]
  push_cast
  ring

theorem limitArrival_step (i : ℕ) (hi : 1 ≤ i) :
    limitArrival (i+1) =
      limitArrival i + (γ-1) * limitCap i + limitW i - limitGain i := by
  by_cases he : i = 1
  · subst i
    change limitArrival 2 = _
    rw [limitArrival, ite_eq_right (by decide), first_arrival, limitArrival, ite_eq_left rfl]
    have hu : limitU 2 = v := by norm_num [limitU, u]
    rw [limitCap, limitW, limitGain, hu, limitU_eq 3 (by decide)]
    rw [show limitU 1 = 1 by simp [limitU]]
    ring
  · have h : 2 ≤ i := by omega
    rw [limitArrival, ite_eq_right (by omega), limitArrival, ite_eq_right he,
      next_arrival _ h, limitCap_eq _ h, limitGain, limitW, limitU_eq _ h,
      limitU_eq (i+2) (by omega), width]
    push_cast
    ring

theorem step_error (l i : ℕ) :
    |(γ-1) * (cap l i - limitCap i) + (W l i - limitW i) + (limitGain i - E l i)| ≤
      32 * c l := by
  have hc := c_pos l
  have hg : |γ-1| ≤ 5 := by rw [abs_le]; constructor <;> linarith [gamma_bounds]
  have hp := mul_le_mul hg (cap_close l i) (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at hp
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (W_close l i), gain_close l i]

theorem arrival_close (l i : ℕ) (hi : 1 ≤ i) :
    |P l i - limitArrival i| ≤ 32 * (i-1 : ℕ) * c l := by
  induction i, hi using Nat.le_induction with
  | base => simp [P, limitArrival]
  | succ i hi ih =>
    rw [P_step _ _ hi, limitArrival_step _ hi, abs_le, Nat.add_sub_cancel]
    rw [abs_le, Nat.cast_sub hi, Nat.cast_one] at ih
    constructor <;> linarith [abs_le.mp (step_error l i)]

/-- Uniform estimate for the pass with its entire common cap. -/
theorem full_close (l i : ℕ) (hi : 2 ≤ i) (him : i ≤ m l) :
    |(P l i + γ * cap l i) - (preCopy + v * (full i).value)| ≤
      32 * (m l : ℝ) * c l := by
  have ha := arrival_close l i (by omega)
  rw [limitArrival, ite_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one,
    abs_le] at ha
  have hg : |γ| ≤ 6 := by rw [abs_le]; constructor <;> linarith [gamma_bounds]
  have hp := mul_le_mul hg (cap_close l i) (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le, limitCap_eq i hi] at hp
  have hm := mul_le_mul_of_nonneg_right
    (show (i : ℝ) ≤ m l by exact_mod_cast him) (c_pos l).le
  rw [full_value, abs_le]
  constructor <;> linarith [c_pos l]

end

end ExplicitMajority.Schedule
