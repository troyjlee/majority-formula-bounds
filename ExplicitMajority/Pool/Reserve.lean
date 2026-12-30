import ExplicitMajority.Pool.Permanent

/-!
# The reserve between B and D

The correction D/B pays for the accumulated losses in the central charge.
Here the constant K is arbitrary and independent of the input.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Schedule.Exact Filter Topology

theorem reserve (K : ℕ) :
    ∀ᶠ l : ℕ in atTop, T l ^ (K * m l ^ 2) ≤ 2 ^ root l := by
  have ht : Tendsto (fun j : ℕ => (6 : ℝ) * K * ((j : ℝ) ^ 4 / 2^j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt 4
      (show (1 : ℝ) < 2 by norm_num)).const_mul (6 * (K : ℝ))
  filter_upwards [m_power 2, m_atTop.eventually
    (ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))] with l hpower hl
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hl
  have hu : (2:ℕ)^(2*m l) ≤ l := by exact_mod_cast hpower
  rw [two_mul, pow_add] at hu
  have hs : (2:ℕ)^m l ≤ root l := by
    have hh : l ≤ root l * root l := by
      have : l-1 < ((l-1).sqrt+1)*((l-1).sqrt+1) := Nat.lt_succ_sqrt (l-1)
      unfold root
      omega
    by_contra! hx
    exact (hu.trans hh).not_gt (Nat.mul_self_lt_mul_self hx)
  rw [T, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 6*m l^2*(K*m l^2) := Nat.mul_le_mul_right _ (clog_bound l)
    _ = 6*K*m l^4 := by ring
    _ ≤ 2^m l := by exact_mod_cast hl.le
    _ ≤ _ := hs

theorem return_reserve (j : ℕ) : ∀ᶠ l : ℕ in atTop,
    2 * 2^l * ((1+2*T l^j)*totalLoss j l) ≤ D l := by
  filter_upwards [reserve (j+3+2*(j+13))] with l hl
  have ht := two_le_T l
  have hp : 1 ≤ T l^j := Nat.one_le_pow _ _ (by omega)
  have hc : 2*(1+2*T l^j) ≤ T l^(j+3) := by
    have := Nat.pow_le_pow_left ht 3
    rw [pow_add]
    exact (show 2*(1+2*T l^j) ≤ T l^j*8 by omega).trans (Nat.mul_le_mul_left _ this)
  rw [D, pow_add]
  calc
    _ = 2^l * (2*(1+2*T l^j)*totalLoss j l) := by ring
    _ ≤ 2^l * (T l^(j+3)*totalLoss j l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      refine le_trans ?_ hl
      rw [totalLoss, ← pow_add, add_mul (j+3)]
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by have := m_ge l; positivity)) _

theorem A_floor (l r : ℕ) :
    E l r * D l ≤ 2 * ((r*Side.A l:ℕ):ℝ) := by
  have ha : (Affine.mul 2 (Affine.unit - Affine.coeff 1)).eval = 1-2*v+1 := by
    simp; ring
  have h := dyadic_ge l (Affine.mul 2 (Affine.unit - Affine.coeff 1))
  rw [ha, Real.rpow_add (by have := one_le_D l; linarith : 0 < (D l:ℝ)), Real.rpow_one,
    div_le_iff₀ (by norm_num)] at h
  rw [E, Nat.cast_mul, Side.A, mul_assoc, mul_left_comm (2:ℝ), mul_comm (2:ℝ) (dyadic l _ : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem copy_floor (l : ℕ) : (D l:ℝ)^(c l+tau) ≤ 2 * copies l := by
  have hh := (copies_bound l).1
  rw [div_le_iff₀ (by norm_num), mul_comm (copies l:ℝ)] at hh
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (one_le_D l)
    (by linarith [c_pos l])) hh

end ExplicitMajority.Pool
