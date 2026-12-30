import ExplicitMajority.Schedule.Certificate

/-!
# The infinite geometric tail

Starting at source 14 there are no further contractions. The full and arriving
prices have exact parity-dependent slopes in the normalized width. The proof is
by induction, with the initial values reduced to rational identities.
-/

namespace ExplicitMajority.Schedule

theorem drop_tail (i : ℕ) (hi : 14 ≤ i) : drop i = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 14 := ⟨i-14, by omega⟩
  rfl

theorem u_step (i : ℕ) (hi : 2 ≤ i) : u (i+1) = (u i - drop i)/2 := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i-2, by omega⟩
  rfl

theorem u_half (i : ℕ) (hi : 14 ≤ i) : u (i+1) = u i / 2 := by
  rw [u_step _ (by omega), drop_tail _ hi, sub_zero]

theorem u_scaled (i : ℕ) (hi : 14 ≤ i) : u i * 2^(i-2) = 0.13559352 := by
  induction i, hi using Nat.le_induction with
  | base => decide +kernel
  | succ i hi ih =>
    rw [u_half i hi, show i+1-2 = i-2+1 by omega, pow_succ]
    linarith

theorem u_tail (i : ℕ) (hi : 14 ≤ i) : 0 < u i ∧ u i ≤ u 14 := by
  induction i, hi using Nat.le_induction with
  | base => decide +kernel
  | succ i hi ih =>
    rw [u_half i hi]
    constructor <;> linarith

theorem u_pos (i : ℕ) (hi : 2 ≤ i) : 0 < u i := by
  by_cases h : 14 ≤ i
  · exact (u_tail i h).1
  have hp : receivers.all (fun j => decide (0 < u j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hp i (receiver_mem hi (by omega)))

theorem length_tail (i : ℕ) (hi : 14 ≤ i) : length i = u i := by
  rw [length, u_half _ hi]; ring

theorem width_tail (i : ℕ) (hi : 14 ≤ i) : width i = 3 * u i / 4 := by
  rw [width, u_half (i+1) (by omega), u_half _ hi]; ring

theorem saving_tail (i : ℕ) (hi : 14 ≤ i) :
    saving i = if i%2 = 0 then 0 else u i / 8 := by
  rw [saving, u_half (i+2) (by omega), u_half (i+1) (by omega), u_half _ hi]
  split <;> ring

theorem cut_tail (i : ℕ) (hi : 14 ≤ i) : cut i = target - total := by
  have h : previous i = total := by
    induction i, hi using Nat.le_induction with
    | base => exact parameters.1
    | succ i hi ih => rw [previous, drop_tail _ hi, ih, add_zero]
  rw [cut, h, drop_tail _ hi, sub_zero]

noncomputable def coeff (i : ℕ) : ℝ :=
  1/2 - γ + if i%2 = 0 then 1/12 else 1/6

theorem full_value (i : ℕ) :
    (full i).value = (arrival i).value + (length i : ℝ) * γ := by
  simp [full]

theorem full_tail (i : ℕ) (hi : 14 ≤ i) : (full i).value = coeff i * u i := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h₁ : (full 14).fixed = (1/2 + 1/12) * u 14 := by decide +kernel
    have h₂ : (full 14).slope = -u 14 := by decide +kernel
    rw [Line.value, h₁, h₂, coeff, ite_eq_left (by decide)]
    push_cast
    ring
  | succ i hi ih =>
    rw [full_value, next_arrival _ (by omega), length_tail _ hi,
      length_tail (i+1) (by omega), u_half _ hi, width_tail _ hi, saving_tail _ hi]
    rw [full_value, length_tail _ hi] at ih
    unfold coeff at ih ⊢
    split_ifs at ih ⊢ <;> try omega
    all_goals push_cast; linarith

theorem arrival_tail (i : ℕ) (hi : 14 ≤ i) :
    (arrival i).value = (coeff i - γ) * u i := by
  have h := full_tail i hi
  rw [full_value, length_tail _ hi] at h
  linarith

theorem tail_amplified (i : ℕ) (hi : 14 ≤ i) :
    (0.00001488084 : ℝ) < (beta2 : ℝ) * (cut i : ℝ) - 2 * u i / 3 := by
  have hq : (0.00001488084 : ℚ) < beta2 * (target - total) - 2 * u 14 / 3 := by decide +kernel
  have h : (0.00001488084 : ℚ) < beta2 * cut i - 2 * u i / 3 := by
    rw [cut_tail _ hi]
    linarith [(u_tail i hi).2]
  have he := Rat.cast_lt (K := ℝ) |>.mpr h
  norm_num at he
  linarith

/-- The non-amplified ordinary, signed, delayed, special and companion slopes,
plus the delayed-arrival inequality and the per-rank comparison. -/
theorem tail_slopes (i : ℕ) :
    let h := coeff i
    let p := h - γ
    h + (kappa64 : ℝ) < 0 ∧ h + (γ + kappa64)/2 < 0 ∧ h < p/4 ∧
    h + γ ≤ 2/3 ∧ (i%2 = 1 →
      p + 3*(γ+1)/2 < 0 ∧
      h - 1/4 + 3*(γ+1)/4 < 0 ∧
      h - 1/4 + 3*(γ+kappa64)/8 < 0 ∧
      h - 1/4 + 2*γ*(3/8) < 0 ∧ 0 < (γ-2)/8) := by
  have hg := gamma_bounds
  simp only [coeff, kappa64]
  split <;> norm_num <;> repeat' first | apply And.intro | intro
  all_goals linarith

end ExplicitMajority.Schedule
