import ExplicitMajority.Pool.Cutoff

/-!
# Exact cutoffs and room for transfers

All cutoffs are integers, including when the window crosses two periods.
A polynomial loss T^a is arbitrary but fixed in advance.
-/

namespace ExplicitMajority.Pool

open Global.Scale Side Filter

variable {l i k : ℕ}

def capBits (l : ℕ) := mBits l - q l

/-- k is the target level of the slice ending at this reference cutoff.
The next slice goes to k+1. -/
def cut (l i k : ℕ) := 2^(capBits l + widthBits l k - widthBits l i)

theorem cut_pos (l i k : ℕ) : 0 < cut l i k := Nat.two_pow_pos _

theorem cut_last (l i : ℕ) : cut l i i = K l := by
  rw [cut, Nat.add_sub_cancel]
  rfl

theorem cut_mono (l i : ℕ) : Monotone (cut l i) := by
  intro k j h
  have ht := width_mono l h
  unfold S at ht
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ht
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cut_le (l : ℕ) (hi : k ≤ i) : cut l i k ≤ K l :=
  (cut_mono l i hi).trans_eq (cut_last l i)

theorem cross (hl : 4096 ≤ l) (hi : i ≤ k+depth l) :
    extra l*(i/block l) ≤ extra l*(k/block l) + 2*u l := by
  have hx := indices hl
  have hb : 0 < block l := by omega
  have hd : i/block l ≤ k/block l + 2 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb]
    have := Nat.div_add_mod' k (block l)
    have := Nat.mod_lt k hb
    rw [Nat.succ_mul, Nat.add_mul]
    omega
  have he := Nat.mul_le_mul_left (extra l) hd
  rw [mul_add] at he
  omega

theorem width_step (hl : 4096 ≤ l) (hi : i ≤ k+depth l) :
    widthBits l i ≤ widthBits l k + h l * depth l + 2*u l := by
  have he := cross hl hi
  have ht := Nat.mul_le_mul_left (h l) hi
  rw [mul_add] at ht
  unfold widthBits
  omega

theorem cut_eq (hl : 4096 ≤ l) (hi : i ≤ k+depth l) :
    cut l i k * S l i = K l * S l k := by
  have hh := width_step hl hi
  have hd := depth_bounds hl
  have ht := (h_bounds hl).2.2.2
  rw [mul_comm (depth l)] at ht
  have := q_le l
  have := u_bounds l
  rw [cut, S, S, K, ← pow_add, ← pow_add, Nat.sub_add_cancel]
  · rfl
  · unfold capBits mBits
    omega

theorem cube_room (hl : 4096^2 ≤ l) : 12*depth l ≤ cube l := by
  have hd : 4096 ≤ depth l := Nat.le_sqrt.mpr hl
  have hu : depth l * depth l ≤ l := Nat.sqrt_le l
  have hc : l^2 ≤ cube l^3 := Nat.find_spec (cube_exists l)
  apply (Nat.pow_le_pow_iff_left (show (3:ℕ) ≠ 0 by decide)).mp
  calc
    _ = 1728 * depth l^3 := by ring
    _ ≤ depth l * depth l^3 := Nat.mul_le_mul_right _ (by omega)
    _ = (depth l * depth l)^2 := by ring
    _ ≤ l^2 := Nat.pow_le_pow_left hu _
    _ ≤ _ := hc

theorem center_scale (hl : 4096^2 ≤ l) : 2 * A l ≤ K l * U l := by
  have hm := cube_room hl
  have ht := depth_bounds (l := l) (by omega)
  have := q_le l
  refine (Nat.mul_le_mul_left _ (A_le (by omega : 4096 ≤ l))).trans ?_
  rw [K, U, ← pow_mul, ← pow_succ', ← pow_add, mBits]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cut_mean (hl : 4096^2 ≤ l) (hi : i ≤ k+depth l)
    {r x : ℕ} (hx : x * (U l * H l^i) ≤ r*A l) :
    2*x ≤ r*S l i*cut l i k := by
  have hu : 0 < U l := Nat.two_pow_pos _
  have hh : 0 < H l := Nat.two_pow_pos _
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hu (Nat.pow_pos (n := i) hh))
  calc
    _ = 2 * (x * (U l * H l^i)) := mul_assoc _ _ _
    _ ≤ 2 * (r*A l) := Nat.mul_le_mul_left _ hx
    _ = r * (2 * A l) := mul_left_comm _ _ _
    _ ≤ r * (K l * U l) := Nat.mul_le_mul_left _ (center_scale hl)
    _ ≤ r * (K l * S l k * (U l * H l^i)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)))
    _ = _ := by rw [← cut_eq (by omega) hi]; ring

end ExplicitMajority.Pool
