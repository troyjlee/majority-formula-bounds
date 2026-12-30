import ExplicitMajority.Pool.Reserve

/-!
# The first comparison's far-tail cutoff

The integer choice Z = BUH² dominates the drift scale and lies below
the first common cap. The factor H absorbs every fixed power of T.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Side Schedule.Exact Filter

variable {l : ℕ}

def Z (l : ℕ) := 2^l * U l * H l^2

theorem Z_pos (l : ℕ) : 0 < Z l := by unfold Z U H; positivity

theorem drift_cut (hl : 4096 ≤ l) : 4 * D l ≤ Z l := by
  have hd := depth_bounds hl
  have hr : root l ≤ depth l + 1 := root_le l
  have hu := u_bounds l
  rw [Z, D, U, H, show 4 = (2:ℕ)^2 from rfl, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Z_le_A (hl : 4096 ≤ l) : Z l ≤ A l := by
  rw [Z, U, H, A, dyadic, ← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [bits_eq]
  apply Nat.le_floor
  have he : (Affine.mul 2 (Affine.unit - Affine.coeff 1)).eval = 2-2*v := by simp; ring
  rw [he]
  have hw : 2*(l+u l+h l*2) ≤ 3*l := by
    have := u_bounds l
    have := depth_bounds hl
    have := h_bounds hl
    omega
  have hw' : 2*((l+u l+h l*2:ℕ):ℝ) ≤ 3*(l:ℝ) := by exact_mod_cast hw
  have hu : (3:ℝ)/2 ≤ 2-2*v := by linarith [v_bounds.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [Nat.cast_add l (root l)]
  linarith [Nat.cast_nonneg (α := ℝ) (root l)]

theorem first_cap (K l : ℕ) : common K l 1 = A l * boost K l := by
  rw [common, A, dyadic, dyadic, bits_eq, bits_eq, cap_eval, Schedule.cap,
    Schedule.U_one, Schedule.U_two]
  simp

theorem cap_large (K l : ℕ) : 16*A l ≤ common K l 1 := by
  rw [first_cap, mul_comm, boost]
  apply Nat.mul_le_mul_left
  have hm := m_ge l
  have he : 4 ≤ (K+4)*m l^2 :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.pow_le_pow_left (two_le_T l) 4).trans
    (Nat.pow_le_pow_right (by have := two_le_T l; omega) he)

theorem depth_le_h (hl : 4096 ≤ l) : depth l + 2 ≤ h l := by
  have hd := depth_bounds hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < depth l by omega)
  rw [mul_add, mul_comm (depth l) 2]
  exact (Nat.add_le_add_right (Nat.sqrt_le l) _).trans (h_bounds hl).2.2.1

theorem H_reserve (a : ℕ) : ∀ᶠ l : ℕ in atTop, T l^a ≤ H l := by
  filter_upwards [reserve a, eventually_ge_atTop 4096] with l h hl
  have hh := depth_le_h hl
  have hr : root l ≤ depth l + 1 := root_le l
  have hm := m_ge l
  refine le_trans (Nat.pow_le_pow_right (by have := two_le_T l; omega)
    (Nat.le_mul_of_pos_right a (show 0 < m l^2 by positivity))) ?_
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

end ExplicitMajority.Pool
