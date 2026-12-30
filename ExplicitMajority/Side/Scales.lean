import ExplicitMajority.Schedule.Layout
import ExplicitMajority.Global.Assembly

/-!
# Side levels in binary logarithmic units

Here l = log₂ B. We take M = B² 2^⌈l^(2/3)⌉ / U so the rounding of M and U
is coupled. Each division of physical dimensions is exact on the large branch.
-/

namespace ExplicitMajority.Side

open Global Global.Scale Schedule.Exact

def up (x y : ℕ) := (x+y-1)/y

theorem up_bounds (x : ℕ) {y : ℕ} (hy : 0 < y) :
    x ≤ up x y * y ∧ up x y * y < x + y := by
  have := Nat.div_add_mod' (x+y-1) y
  have := Nat.mod_lt (x+y-1) hy
  unfold up
  omega

theorem cube_exists (l : ℕ) : ∃ t : ℕ, l^2 ≤ t^3 :=
  ⟨l+1, by nlinarith [Nat.zero_le (l^3)]⟩

def cube (l : ℕ) := Nat.find (cube_exists l)

theorem cube_le {l : ℕ} (hl : 4096 ≤ l) : cube l ≤ l/16+1 := by
  apply Nat.find_min'
  apply le_of_mul_le_mul_left _ (by decide : 0 < 4096)
  calc
    4096*l^2 ≤ l*l^2 := Nat.mul_le_mul_right _ hl
    _ = l^3 := by ring
    _ ≤ (16*(l/16+1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

def depth (l : ℕ) := l.sqrt
def h (l : ℕ) := 2 + up l (depth l)
def q (l : ℕ) := Nat.clog 2 (64*(depth l+1))
def u (l : ℕ) := (Affine.mul l (Affine.coeff 2)).down
def mBits (l : ℕ) := 2*l - u l + cube l
def pBits (l : ℕ) := l + mBits l - 2*u l
def block (l : ℕ) := up (2+q l+l-u l) (h l)
def first (l : ℕ) := up (2+q l+l-2*u l) (h l)
def extra (l : ℕ) := 2+q l+l - block l*h l
def widthBits (l i : ℕ) := h l*i + extra l*(i/block l)

def H (l : ℕ) := 2 ^ h l
def Q (l : ℕ) := 2 ^ q l
def U (l : ℕ) := 2 ^ u l
def M (l : ℕ) := 2 ^ mBits l
def K (l : ℕ) := 2 ^ (mBits l - q l)
def Ps (l : ℕ) := 2 ^ (l + mBits l)
def P₀ (l : ℕ) := 2 ^ pBits l
def E₀ (l : ℕ) := 2 ^ extra l
def S (l i : ℕ) := 2 ^ widthBits l i
def A (l : ℕ) := dyadic l (Affine.mul 2 (Affine.unit - Affine.coeff 1))

def params (n : ℕ) : Params where
  B := B n
  d := copies (L n)
  P₀ := P₀ (L n)
  two_le_B := B_ge_two n
  one_le_d := dyadic_pos _ _
  one_le_P₀ := Nat.one_le_pow _ _ (by decide)

theorem u_eq (l : ℕ) : u l = ⌊(l:ℝ)*(2*v)⌋₊ := by
  simp [u, Affine.down_eq, mul_comm]

theorem u_bounds (l : ℕ) : 17*l ≤ 100*u l + 100 ∧ 100*u l ≤ 18*l := by
  have h := Nat.lt_floor_add_one ((l:ℝ)*(2*v))
  have h' := Nat.floor_le (show 0 ≤ (l:ℝ)*(2*v) by have := Schedule.v_pos; positivity)
  rw [← u_eq] at h h'
  have ha := mul_le_mul_of_nonneg_left v_bounds.1.le (Nat.cast_nonneg (α := ℝ) l)
  have hb := mul_le_mul_of_nonneg_left v_bounds.2.le (Nat.cast_nonneg (α := ℝ) l)
  constructor
  · exact_mod_cast (show 17*(l:ℝ) ≤ 100*u l + 100 by linarith)
  · exact_mod_cast (show 100*(u l:ℝ) ≤ 18*l by linarith)

theorem sizes {l : ℕ} (hl : 4096 ≤ l) :
    M l * U l = 2^(2*l + cube l) ∧ Ps l = 2^l * M l ∧ P₀ l * U l ^ 2 = Ps l ∧
    P₀ l ≤ Ps l ∧ Ps l ≤ (2^l)^3 := by
  have := u_bounds l
  have := cube_le hl
  unfold M U Ps P₀ pBits mBits
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul]
  simp only [Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  refine ⟨congrArg (fun i : ℕ => 2^i) (by omega), trivial,
    congrArg (fun i : ℕ => 2^i) (by omega), by omega, by omega⟩

/-- The charge budget uses the D scale. The correction from B to D fits below B². -/
theorem A_le {l : ℕ} (hl : 4096 ≤ l) : A l ≤ (2^l)^2 := by
  have hd : 64 ≤ l.sqrt := Nat.le_sqrt.mpr hl
  have hs : 64*l.sqrt ≤ l := (Nat.mul_le_mul_right _ hd).trans (Nat.sqrt_le l)
  have hr : 32*root l ≤ l := by have := root_le l; omega
  unfold A dyadic
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [bits_eq]
  have hr' : 32*(root l:ℝ) ≤ l := by exact_mod_cast hr
  have hv : (Affine.mul 2 (Affine.unit - Affine.coeff 1)).eval = 2-2*v := by
    simp; ring
  rw [hv]
  have hx : (0:ℝ) ≤ 2 - 2*v := by linarith [v_bounds.2]
  have he := Nat.floor_le (show 0 ≤ ((l + root l : ℕ):ℝ)*(2-2*v) by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  refine he.trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left v_bounds.1.le
    (show (0:ℝ) ≤ l + (root l : ℝ) by positivity)]

end ExplicitMajority.Side
