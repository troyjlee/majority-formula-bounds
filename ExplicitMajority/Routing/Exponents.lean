import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponents of the passes (§5.4)

Manuscript §5.4, (eq:widths): with `m` passes and nonnegative contraction exponents `δ_i`,

  `c = (v − Σ_{i≥2} 2^{i−2} δ_i)/(2^{m−1} − 1)`, `u_1 = 1`, `u_2 = v`,
  `u_{i+1} = (u_i − δ_i − c)/2` (`2 ≤ i ≤ m`), `x_1 = 0`, `x_i = b − c − δ_i` (`i ≥ 2`),
  `l_i = 2(u_i − u_{i+1})`, `w_i = u_i − u_{i+2}`,

"Thus `u_m = c`, `u_{m+1} = 0` and `l_1 = a`. The numerator defining `c` is `.13559352v`", and
(eq:moment) `x_i + l_i = b + u_i`, `(x_i + b + u_i)/2 = b + u_{i+1}`. Split passes: for odd
`j ≤ m − 3`, `e_j = (u_{j+2} − u_{j+3} − 16c)^+`, `t_j = u_{j+2} + e_j + c`; "then
`w_{j+1} − t_j ≥ 16c`". Here `a = 2 − 2v` and `b = a − 1`.

The recursion is taken as a hypothesis on real sequences (real division cannot be a computable
definition here); the sum `Σ_{i≥2}` runs over `2 ≤ i ≤ m`, which contains the support of `δ`
(the passes `5, …, 13`, and `m ≥ 25`).

* `widths_closed`: `2^{i−2} u_i = v − Σ_{2≤k<i} 2^{k−2}(δ_k + c)` for `2 ≤ i ≤ m + 1`.
* `widths_last`: `u_{m+1} = 0` and `u_m = c` (when `δ_m = 0`).
* `widths_nonneg`, `widths_gap`: `u_i ≥ 0` for `2 ≤ i ≤ m + 1` and `u_i − u_{i+1} ≥ c` for
  `2 ≤ i ≤ m`; `cap_exponent`: `l_i = u_i + δ_i + c`.
* `widths_moment`: (eq:moment) for `1 ≤ i ≤ m` (at `i = 1` with `x_1 = 0`, `u_1 = 1`, `b = 1 − 2v`),
  and `l_1 = a`.
* `forward_gap`: `w_i − (u_i − u_{i+1}) = u_{i+1} − u_{i+2}`: the forward cut exceeds the scale of
  the signed mean by the gap `≥ c`.
* `split_gap`: `w_{j+1} − t_j ≥ 16c` when `e_j > 0`; `split_main_gap`: the main forward cut
  `w_j − e_j` exceeds the signed-mean scale `u_j − u_{j+1}` by `≥ 17c`, and the companion's
  allowance exponent `u_{j+2} + e_j` is at most `u_{j+1}`.
* `schedule_numerator`: with the table of §5.2 (`deltaTable`, the `δ_i/v`),
  `1 − Σ_{i≥2} 2^{i−2} δ_i/v = .13559352`, and `Σ δ_i/v = .02500121 = s_0`.
-/

namespace ExplicitMajority

namespace Routing

open Finset

section Widths

variable {m : ℕ} {u δ : ℕ → ℝ} {v c : ℝ}

/-- The closed form of the width recursion. -/
theorem widths_closed (h2 : u 2 = v)
    (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c) :
    ∀ i, 2 ≤ i → i ≤ m + 1 →
      (2 : ℝ) ^ (i - 2) * u i = v - ∑ k ∈ Ico 2 i, (2 : ℝ) ^ (k - 2) * (δ k + c) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; simp [h2]
  | succ i hi ih =>
    intro him
    have h := hrec i hi (by omega)
    have ih' := ih (by omega)
    rw [sum_Ico_succ_top hi]
    have : (2 : ℝ) ^ (i + 1 - 2) = 2 ^ (i - 2) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [this]
    linear_combination (2 : ℝ) ^ (i - 2) * h + ih'

theorem sum_two_pow_Ico (m : ℕ) : ∑ k ∈ Ico 2 (m + 1), (2 : ℝ) ^ (k - 2) = 2 ^ (m - 1) - 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with hn | hn
    · interval_cases n; simp
    · rw [sum_Ico_succ_top (by omega), ih]
      have : (2 : ℝ) ^ (n + 1 - 1) = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [this, show n + 1 - 2 = n - 1 by omega]
      ring

/-- **The last two exponents**: `u_{m+1} = 0` and `u_m = δ_m + c`, so `u_m = c` when `δ_m = 0`. -/
theorem widths_last (hm : 2 ≤ m) (h2 : u 2 = v)
    (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c)
    (hc : c * (2 ^ (m - 1) - 1) = v - ∑ k ∈ Ico 2 (m + 1), (2 : ℝ) ^ (k - 2) * δ k)
    (hδm : δ m = 0) : u (m + 1) = 0 ∧ u m = c := by
  have hcl := widths_closed h2 hrec (m + 1) (by omega) le_rfl
  have hsplit : ∑ k ∈ Ico 2 (m + 1), (2 : ℝ) ^ (k - 2) * (δ k + c) =
      ∑ k ∈ Ico 2 (m + 1), (2 : ℝ) ^ (k - 2) * δ k + c * (2 ^ (m - 1) - 1) := by
    rw [← sum_two_pow_Ico m, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hsplit, hc] at hcl
  have h0 : u (m + 1) = 0 := by
    have hp : (0 : ℝ) < 2 ^ (m + 1 - 2) := by positivity
    have : (2 : ℝ) ^ (m + 1 - 2) * u (m + 1) = 0 := by rw [hcl]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp.ne'
    · exact h
  refine ⟨h0, ?_⟩
  have := hrec m hm le_rfl
  rw [h0, hδm] at this
  linarith

/-- **The exponents are nonnegative**: `u_i ≥ 0` for `2 ≤ i ≤ m + 1`. -/
theorem widths_nonneg (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c)
    (hlast : u (m + 1) = 0) (hδ : ∀ i, 0 ≤ δ i) (hc : 0 ≤ c) :
    ∀ i, 2 ≤ i → i ≤ m + 1 → 0 ≤ u i := by
  intro i hi him
  obtain ⟨k, rfl⟩ : ∃ k, i = m + 1 - k := ⟨m + 1 - i, by omega⟩
  induction k with
  | zero => simp [hlast]
  | succ k ih =>
    have h := hrec (m + 1 - (k + 1)) hi (by omega)
    have h' : m + 1 - (k + 1) + 1 = m + 1 - k := by omega
    rw [h'] at h
    have := ih (by omega) (by omega)
    linarith [hδ (m + 1 - (k + 1))]

/-- **The gaps**: `u_i − u_{i+1} = u_{i+1} + δ_i + c ≥ c` for `2 ≤ i ≤ m`. -/
theorem widths_gap (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c)
    (hlast : u (m + 1) = 0) (hδ : ∀ i, 0 ≤ δ i) (hc : 0 ≤ c) :
    ∀ i, 2 ≤ i → i ≤ m → c ≤ u i - u (i + 1) := by
  intro i hi him
  have h := hrec i hi him
  have := widths_nonneg hrec hlast hδ hc (i + 1) (by omega) (by omega)
  linarith [hδ i]

/-- The cap exponent: `l_i = 2(u_i − u_{i+1}) = u_i + δ_i + c` for `2 ≤ i ≤ m`. -/
theorem cap_exponent (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c)
    {i : ℕ} (hi : 2 ≤ i) (him : i ≤ m) : 2 * (u i - u (i + 1)) = u i + δ i + c := by
  have := hrec i hi him
  linarith

/-- **(eq:moment)**, for `1 ≤ i ≤ m`: `x_i + l_i = b + u_i` and `(x_i + b + u_i)/2 = b + u_{i+1}`,
with `x_1 = 0`, `x_i = b − c − δ_i` (`i ≥ 2`), `l_i = 2(u_i − u_{i+1})`, `u_1 = 1`, `u_2 = v`,
`b = 1 − 2v`. Also `l_1 = a = 2 − 2v`. -/
theorem widths_moment {x l : ℕ → ℝ} {b : ℝ} (hu1 : u 1 = 1) (h2 : u 2 = v)
    (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c) (hb : b = 1 - 2 * v)
    (hx1 : x 1 = 0) (hx : ∀ i, 2 ≤ i → x i = b - c - δ i) (hl : ∀ i, l i = 2 * (u i - u (i + 1))) :
    (∀ i, 1 ≤ i → i ≤ m → x i + l i = b + u i ∧ (x i + b + u i) / 2 = b + u (i + 1)) ∧
      l 1 = 2 - 2 * v := by
  refine ⟨fun i hi him => ?_, by rw [hl, hu1, h2]; ring⟩
  rcases Nat.lt_or_ge i 2 with h | h
  · obtain rfl : i = 1 := by omega
    rw [hx1, hl, hu1, h2, hb]
    constructor <;> ring
  · have hr := hrec i h him
    rw [hx i h, hl]
    constructor <;> linarith

/-- **The forward cut and the signed mean**: with `w_i = u_i − u_{i+2}`,
`w_i − (u_i − u_{i+1}) = u_{i+1} − u_{i+2}`. -/
theorem forward_gap (i : ℕ) : (u i - u (i + 2)) - (u i - u (i + 1)) = u (i + 1) - u (i + 2) := by
  ring

/-- **The split-pass gap** (§5.4): if `e_j = (u_{j+2} − u_{j+3} − 16c)^+ > 0` and
`t_j = u_{j+2} + e_j + c`, then `w_{j+1} − t_j ≥ 16c`, where `w_{j+1} = u_{j+1} − u_{j+3}`. -/
theorem split_gap (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c) (hδ : ∀ i, 0 ≤ δ i)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m)
    (he : 0 < max (u (j + 2) - u (j + 3) - 16 * c) 0) :
    16 * c ≤ (u (j + 1) - u (j + 3)) - (u (j + 2) + max (u (j + 2) - u (j + 3) - 16 * c) 0 + c) := by
  have hr := hrec (j + 1) (by omega) hjm
  have hmax : max (u (j + 2) - u (j + 3) - 16 * c) 0 = u (j + 2) - u (j + 3) - 16 * c := by
    rcases le_total (u (j + 2) - u (j + 3) - 16 * c) 0 with h | h
    · rw [max_eq_right h] at he; exact absurd he (lt_irrefl 0)
    · exact max_eq_left h
  rw [hmax]
  have : j + 1 + 1 = j + 2 := rfl
  rw [this] at hr
  linarith [hδ (j + 1)]

/-- **The main forward cut at a split pass** exceeds the signed-mean scale: with `e_j > 0`,
`(w_j − e_j) − (u_j − u_{j+1}) = u_{j+3} + δ_{j+1} + 17c ≥ 17c`; hence also the companion's
allowance exponent `u_{j+2} + e_j` is at most `u_{j+1} − 17c`. -/
theorem split_main_gap (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c)
    (hlast : u (m + 1) = 0) (hδ : ∀ i, 0 ≤ δ i) (hc : 0 ≤ c) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 2 ≤ m)
    (he : 0 < max (u (j + 2) - u (j + 3) - 16 * c) 0) :
    17 * c ≤ ((u j - u (j + 2)) - max (u (j + 2) - u (j + 3) - 16 * c) 0) - (u j - u (j + 1)) ∧
      u (j + 2) + max (u (j + 2) - u (j + 3) - 16 * c) 0 + 17 * c ≤ u (j + 1) := by
  have hr := hrec (j + 1) (by omega) (by omega)
  have hmax : max (u (j + 2) - u (j + 3) - 16 * c) 0 = u (j + 2) - u (j + 3) - 16 * c := by
    rcases le_total (u (j + 2) - u (j + 3) - 16 * c) 0 with h | h
    · rw [max_eq_right h] at he; exact absurd he (lt_irrefl 0)
    · exact max_eq_left h
  rw [hmax]
  have h3 := widths_nonneg hrec hlast hδ hc (j + 3) (by omega) (by omega)
  have : j + 1 + 1 = j + 2 := rfl
  rw [this] at hr
  constructor <;> linarith [hδ (j + 1)]

end Widths

/-! ### The table of §5.2 -/

/-- The contraction exponents of the schedule, `δ_i / v` (§5.2): nonzero only at the passes
`5, 7, 9, 11, 13`. -/
def deltaTable (i : ℕ) : ℚ :=
  if i = 5 then 1222513 / 10 ^ 8 else
  if i = 7 then 1082054 / 10 ^ 8 else
  if i = 9 then 166361 / 10 ^ 8 else
  if i = 11 then 25421 / 10 ^ 8 else
  if i = 13 then 3772 / 10 ^ 8 else 0

theorem sum_deltaTable_eq {f : ℕ → ℚ} {m : ℕ} (hm : 13 ≤ m) :
    ∑ k ∈ Ico 2 (m + 1), f k * deltaTable k =
      f 5 * deltaTable 5 + f 7 * deltaTable 7 + f 9 * deltaTable 9 + f 11 * deltaTable 11 +
        f 13 * deltaTable 13 := by
  have hsub : ({5, 7, 9, 11, 13} : Finset ℕ) ⊆ Ico 2 (m + 1) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    simp only [mem_Ico]
    omega
  rw [← sum_subset hsub]
  · simp only [mem_insert, mem_singleton, not_false_eq_true, sum_insert,
      Nat.reduceEqDiff, or_self, sum_singleton]
    ring
  · intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [deltaTable, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2]

/-- **The numerator of `c` and `s_0`** (§5.2, §5.4): for `m ≥ 13`,
`1 − Σ_{i≥2} 2^{i−2} δ_i/v = .13559352` and `Σ_i δ_i/v = .02500121`. -/
theorem schedule_numerator {m : ℕ} (hm : 13 ≤ m) :
    1 - ∑ k ∈ Ico 2 (m + 1), (2 : ℚ) ^ (k - 2) * deltaTable k = 13559352 / 10 ^ 8 ∧
      ∑ k ∈ Ico 2 (m + 1), deltaTable k = 2500121 / 10 ^ 8 := by
  constructor
  · rw [sum_deltaTable_eq (f := fun k => (2 : ℚ) ^ (k - 2)) hm]
    norm_num [deltaTable]
  · have := sum_deltaTable_eq (f := fun _ => (1 : ℚ)) hm
    simp only [one_mul] at this
    rw [this]
    norm_num [deltaTable]

end Routing

end ExplicitMajority
