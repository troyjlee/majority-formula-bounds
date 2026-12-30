import ExplicitMajority.Mixer.Elimination

/-!
# Deciding the spectral hypothesis for three supplied matchings

Write A for the bipartite adjacency matrix. On all vectors we test the rational
matrix 8 w I + J - w Aᵀ A, where J is the all-ones matrix. Its constant mode
vanishes. On the centered subspace the required bound is exactly its positivity.
No eigensolver or floating point approximation enters the decision.
-/

namespace ExplicitMajority.Mixer

open Elimination

variable {w : ℕ} (σ : Fin 3 → Equiv.Perm (Fin w))

def entry (k i : Fin w) : ℚ := ∑ c, if (σ c).symm k = i then 1 else 0

def gram : Mat w := fun i j => (if i = j then 8 * (w:ℚ) else 0) + 1 -
  w * ∑ k, entry σ k i * entry σ k j

def certify := check w (gram σ)

theorem gram_sym : Sym (gram σ) := by
  intro i j
  unfold gram
  simp only [eq_comm (a := i)]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem entry_mul (k : Fin w) (x : Fin w → ℝ) :
    ∑ i, (entry σ k i : ℝ) * x i = ∑ c, x ((σ c).symm k) := by
  unfold entry
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite, ite_mul]

private theorem sum_outer (x : Fin w → ℝ) :
    ∑ i, ∑ j, (∑ k, (entry σ k i : ℝ) * entry σ k j) * x i * x j =
      ∑ k, (∑ c, x ((σ c).symm k))^2 := by
  simp only [Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← entry_mul, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_form (x : Fin w → ℝ) :
    form (gram σ) x = 8 * w * ∑ i, x i ^ 2 + (∑ i, x i)^2 -
      w * ∑ k, (∑ c, x ((σ c).symm k))^2 := by
  rw [← sum_outer, sq (∑ i, x i), Finset.sum_mul_sum]
  unfold form gram
  push_cast
  simp only [add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, one_mul,
    mul_assoc (w:ℝ)]
  congr 1
  · simp [apply_ite, ite_mul, sq, mul_assoc, Finset.mul_sum]
  · simp only [Finset.mul_sum, mul_assoc]

theorem certify_sound (h : certify σ = true) : Spectral σ := by
  rcases Nat.eq_zero_or_pos w with he|hw
  · exact spectral_of_le_one σ (by omega)
  rw [certify, check_iff _ (gram_sym σ)] at h
  intro x hx
  have ht := h x
  rw [gram_form, hx, zero_pow (by decide)] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (w:ℝ) by positivity)
  linarith

private theorem shifted_sq (x : Fin w → ℝ) (t : ℝ) :
    ∑ i, (x i - t)^2 = ∑ i, x i^2 - 2*t*∑ i, x i + w*t^2 := by
  simp_rw [show ∀ a : ℝ, (a-t)^2 = a^2-2*t*a+t^2 by intro; ring]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem certify_complete (h : Spectral σ) : certify σ = true := by
  rw [certify, check_iff _ (gram_sym σ)]
  intro x
  rw [gram_form]
  rcases Nat.eq_zero_or_pos w with he|hw
  · subst w; simp
  let t := (∑ i, x i) / w
  have ht : (w:ℝ) * t = ∑ i, x i := mul_div_cancel₀ _ (by positivity)
  have hx : (∑ i, (x i - t)) = 0 := by simp [Finset.sum_sub_distrib, ht]
  have hh := h (fun i => x i - t) hx
  have hy (k : Fin w) : ∑ c, (x ((σ c).symm k) - t) = (∑ c, x ((σ c).symm k)) - 3*t := by
    simp [Finset.sum_sub_distrib]
  have hz : (∑ k, ∑ c, x ((σ c).symm k)) = 3 * ∑ i, x i := by
    rw [Finset.sum_comm]
    simp [Equiv.sum_comp]
  simp only [hy] at hh
  rw [shifted_sq, shifted_sq, hz] at hh
  rw [← ht] at hh ⊢
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg w)]

theorem certify_iff : certify σ = true ↔ Spectral σ :=
  ⟨certify_sound σ, certify_complete σ⟩

end ExplicitMajority.Mixer
