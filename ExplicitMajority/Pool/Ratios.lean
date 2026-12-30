import ExplicitMajority.Pool.Transfers

/-!
# Transfer ratios after paying for the copies

The inequalities are in multiplication form. H can absorb an arbitrary
fixed polynomial in T, including the cost of summing the incoming sources.
-/

namespace ExplicitMajority.Pool

open Side

variable {l i k : ℕ}

/-- The first, unrestricted piece travels inward by depth l levels. -/
theorem inward (hl : 4096 ≤ l) (hi : depth l ≤ i) :
    H l * 2^l * (U l * H l^(i-depth l)) ≤ U l * H l^i := by
  have hd := depth_bounds hl
  have hh := h_bounds hl
  have he : H l * 2^l ≤ H l ^ depth l := by
    rw [H, ← pow_add, ← pow_mul, mul_comm (h l)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ H l^depth l * (U l * H l^(i-depth l)) := Nat.mul_le_mul_right _ he
    _ = _ := by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hi]

/-- For subsequent pieces, the tail past the cutoff for k pays for
the move to k+1. -/
theorem successive (hl : 4096 ≤ l) (hi : i ≤ k+depth l) :
    H l * 2^l * (U l * H l^(k+1)) ≤ (U l * H l^i) * cut l i k := by
  have hd := depth_bounds hl
  have hh := h_bounds hl
  have hq := q_le l
  have hu := u_bounds l
  have he := cross hl hi
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S l i from Nat.two_pow_pos _)
  rw [mul_assoc (U l * H l^i), cut_eq hl hi]
  unfold H U S K mBits widthBits
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_add, mul_one]
  omega

theorem block_log (hl : 4096 ≤ l) :
    2+q l+l-u l ≤ h l * block l ∧ h l * block l < 2+q l+l-u l+h l := by
  rw [mul_comm]
  exact up_bounds _ (show 0 < h l by have := h_bounds hl; omega)

theorem first_log (hl : 4096 ≤ l) :
    2+q l+l-2*u l ≤ h l * first l ∧ h l * first l < 2+q l+l-2*u l+h l := by
  rw [mul_comm (h l)]
  exact up_bounds _ (show 0 < h l by have := h_bounds hl; omega)

/-- The remainder goes to the same offset in the next block. -/
theorem outward (hl : 4096^2 ≤ l) (i : ℕ) :
    H l * 2^l * (U l * H l^(i+block l)) ≤ (U l * H l^i) * K l := by
  have hl' : 4096 ≤ l := by omega
  have hm := cube_room hl
  have hd := depth_bounds hl'
  have hh := h_bounds hl'
  have hq := q_le l
  have hu := u_bounds l
  have hb := block_log hl'
  unfold H U K mBits
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_add (h l)]
  omega

/-- The center's overflow above K goes to level j₀. -/
theorem exterior (hl : 4096^2 ≤ l) :
    H l * 2^l * (U l * H l^first l) ≤ K l := by
  have hl' : 4096 ≤ l := by omega
  have hm := cube_room hl
  have hd := depth_bounds hl'
  have hh := h_bounds hl'
  have hq := q_le l
  have hu := u_bounds l
  have hb := first_log hl'
  unfold H U K mBits
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Each reference profile used on a side level fits the fine columns. -/
theorem cap_fits (hl : 4096 ≤ l) : K l ≤ Ps l := by
  rw [K, Ps]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Global.Scale Schedule.Exact Filter

theorem budget_bits (l : ℕ) :
    bits l (Affine.mul 2 (Affine.unit - Affine.coeff 1)) + u l ≤ 2*l + 2*root l := by
  have he : (Affine.mul 2 (Affine.unit - Affine.coeff 1)).eval = 2-2*v := by simp; ring
  rw [bits_eq, he, u_eq]
  have hp : (0:ℝ) ≤ 2-2*v := by linarith [v_bounds.2]
  have ha := Nat.floor_le (show 0 ≤ ((l+root l:ℕ):ℝ)*(2-2*v) by positivity)
  have hu := Nat.floor_le (show 0 ≤ (l:ℝ)*(2*v) by have := Schedule.v_pos; positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add]
  refine (add_le_add ha hu).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (root l)) Schedule.v_pos.le]

theorem cap_room (hl : 4096^2 ≤ l) : A l * H l ≤ Side.K l := by
  have hc := cube_room hl
  have hr : root l ≤ depth l + 1 := root_le l
  have hd := depth_bounds (by omega : 4096 ≤ l)
  have := h_bounds (by omega : 4096 ≤ l)
  have := q_le l
  have := budget_bits l
  rw [A, dyadic, H, Side.K, mBits, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem central_mean (hl : 4096^2 ≤ l) : 2*A l ≤ Side.K l := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (two_le_H (by omega))).trans (cap_room hl)

theorem common_fits (k : ℕ) : ∀ᶠ l : ℕ in atTop, common k l 1 ≤ Side.K l := by
  filter_upwards [reserve (k+4), eventually_ge_atTop (4096^2)] with l h hl
  have he := depth_le_h (by omega : 4096 ≤ l)
  have hr : root l ≤ depth l + 1 := root_le l
  rw [first_cap]
  exact (Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_right (by decide)
    (show root l ≤ Side.h l by omega)))).trans (cap_room hl)

end ExplicitMajority.Pool
