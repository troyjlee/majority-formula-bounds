import ExplicitMajority.Pool.FirstPass

/-!
# Centering with contracted widths

The exact lane identity cancels one factor of the contraction. The
remaining factor fits under D^u at the receiving pass. Even passes
have no contraction and can use the smaller companion allowance.
-/

namespace ExplicitMajority.Central

open Filter Global Global.Scale Schedule Schedule.Exact Pool

noncomputable def gap (j l r i : ℕ) :=
  (r:ℝ) * (T l:ℝ)^(j*m l) * dyadic l (shrinkExp i)

theorem delta_le {i l : ℕ} (hi : 2 ≤ i) (hm : i ≤ m l) : delta i ≤ U l i := by
  have hu := (finite_schedule l).1.nonneg (i+1) (by omega) (by omega)
  linarith [U_step l i hi, c_pos l]

theorem full_width (l : ℕ) :
    (dyadic l (baseExp l):ℝ) ≤ (D l:ℝ)^(1-2*v-c l) := by
  have h : 0 ≤ (baseExp l).eval := (show 0 ≤ (shrinkExp 2).eval by
    rw [shrink_eval]; exact delta_nonneg _).trans (shrink_le l _)
  simpa only [base_eval] using dyadic_le l h

theorem gap_bound (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r i : ℕ}, 0 < r → 2 ≤ i →
    (lanes l i:ℝ) * gap j l r i ^ 2 / r ≤ E l r * (D l:ℝ)^(delta i) := by
  filter_upwards [Global.Scale.loss_le (2*j) 1] with l ht
  rw [pow_one] at ht
  intro r i hr hi
  have hd : (0:ℝ) < D l := by linarith [one_le_D l]
  have hr' : (0:ℝ) < r := by positivity
  have ha : ((T l:ℝ)^(j*m l)) ^ 2 ≤ (D l:ℝ)^c l := by
    rw [← pow_mul]
    rw [show j*m l*2 = 2*j*m l by ring]
    exact ht
  have hb : (dyadic l (shrinkExp i):ℝ) ≤ (D l:ℝ)^(delta i) := by
    rw [← shrink_eval]
    exact dyadic_le l (by rw [shrink_eval]; exact delta_nonneg i)
  have he : (lanes l i:ℝ) * dyadic l (shrinkExp i) = dyadic l (baseExp l) := by
    exact_mod_cast lanes_mul l i (by omega)
  calc
    _ = r * ((lanes l i:ℝ) * dyadic l (shrinkExp i)) * ((T l:ℝ)^(j*m l))^2 *
        dyadic l (shrinkExp i) := by
      unfold gap
      field_simp
    _ ≤ r * ((D l:ℝ)^(1-2*v-c l)) * (D l:ℝ)^c l * (D l:ℝ)^delta i := by
      rw [he]
      gcongr
      exact full_width l
    _ = _ := by rw [mul_assoc (r:ℝ), ← Real.rpow_add hd, sub_add_cancel, E]

theorem main_gap (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r i : ℕ}, 0 < r → 2 ≤ i → i ≤ m l →
    (lanes l i:ℝ) * gap j l r i ^ 2 / r ≤ scale l r i := by
  filter_upwards [gap_bound j] with l h
  intro r i hr hi hm
  exact (h hr hi).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_D l) (delta_le hi hm))
    ((Nat.cast_nonneg _).trans (r_le_E l r)))

theorem aux_gap (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r i : ℕ}, 0 < r → 2 ≤ i → i%2 = 0 →
    (lanes l i:ℝ) * gap j l r i ^ 2 / r ≤ E l r := by
  filter_upwards [gap_bound j] with l h
  intro r i hr hi he
  simpa only [delta_even i he, Real.rpow_zero, mul_one] using h hr hi

end ExplicitMajority.Central
