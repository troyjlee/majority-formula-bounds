import ExplicitMajority.Schedule.Finite

/-!
# Exact comparisons for rounding the schedule

A comparison of an affine expression in v with a rational reduces to the
sign of an integer linear combination of log (√5 - 1) and log 2. Exponentiation
leaves two numbers in ℤ[√5]. The implementation first tries the certified decimal
bounds, so the larger integer computation is only used for a close call.
-/

namespace ExplicitMajority.Schedule.Exact

/-- Coefficients of (√5 - 1)^i * 2^j in the basis 1, √5. -/
def powers (i j : ℕ) : ℤ × ℤ :=
  (fun p : ℤ × ℤ => (5*p.2-p.1, p.1-p.2))^[i] (2^j, 0)

noncomputable def val (p : ℤ × ℤ) : ℝ := p.1 + p.2 * Real.sqrt 5

theorem val_powers (i j : ℕ) : val (powers i j) = (Real.sqrt 5 - 1)^i * 2^j := by
  induction i with
  | zero => simp [powers, val]
  | succ i ih =>
    rw [pow_succ', mul_assoc, ← ih]
    unfold powers
    rw [Function.iterate_succ_apply']
    simp only [val]
    push_cast
    generalize ((fun p : ℤ × ℤ => (5*p.2-p.1, p.1-p.2))^[i] (2^j, 0)) = p
    linear_combination -(p.2 : ℝ) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

def positiveSide (a b : ℤ) : Bool :=
  if 0 ≤ b then decide (0 ≤ a ∨ a^2 ≤ 5*b^2)
  else decide (0 ≤ a ∧ 5*b^2 ≤ a^2)

theorem positiveSide_iff (a b : ℤ) :
    positiveSide a b = true ↔ 0 ≤ (a:ℝ) + b * Real.sqrt 5 := by
  have he : ((b : ℝ) * Real.sqrt 5)^2 = 5 * b^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  unfold positiveSide
  split
  · rename_i h
    have hb : (0:ℝ) ≤ b := by exact_mod_cast h
    have hx : (0:ℝ) ≤ b * Real.sqrt 5 := by positivity
    rw [decide_eq_true_eq]
    by_cases ha : 0 ≤ a
    · have : (0:ℝ) ≤ a := by exact_mod_cast ha
      simp [ha, add_nonneg this hx]
    · rw [or_iff_right ha]
      have : (a:ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
      rw [add_comm, ← neg_le_iff_add_nonneg, ← sq_le_sq₀ (by linarith) hx, neg_sq, he]
      norm_cast
  · rename_i h
    have hb : (b:ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    have hx := mul_nonpos_of_nonpos_of_nonneg hb.le (Real.sqrt_nonneg 5)
    rw [decide_eq_true_eq, ← neg_le_iff_add_nonneg]
    by_cases ha : 0 ≤ a
    · have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
      rw [and_iff_right ha, ← sq_le_sq₀ (by linarith) ha', neg_sq, he]
      norm_cast
    · have : (a:ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
      simp [ha, show ¬ -(b * Real.sqrt 5) ≤ (a:ℝ) by linarith]

def sign (a b : ℤ) : Bool :=
  let x := powers a.toNat b.toNat
  let y := powers (-a).toNat (-b).toNat
  positiveSide (x.1-y.1) (x.2-y.2)

theorem sign_iff (a b : ℤ) :
    sign a b = true ↔ 0 ≤ a * Real.log (Real.sqrt 5 - 1) + b * Real.log 2 := by
  have hh : 0 < Real.sqrt 5 - 1 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hs (x y : ℤ × ℤ) : positiveSide (x.1 - y.1) (x.2 - y.2) = true ↔ val y ≤ val x := by
    rw [positiveSide_iff, val, val]
    push_cast
    constructor <;> intro h <;> linarith
  have hi (n : ℤ) : (n.toNat:ℝ) - (-n).toNat = n := by
    exact_mod_cast Int.toNat_sub_toNat_neg n
  unfold sign
  dsimp only
  rw [hs, val_powers, val_powers, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  rw [← hi a, ← hi b]
  constructor <;> intro h <;> linarith

def ratSign (a b : ℚ) : Bool := sign (a.num * b.den) (b.num * a.den)

theorem ratSign_iff (a b : ℚ) :
    ratSign a b = true ↔ 0 ≤ a * Real.log (Real.sqrt 5 - 1) + b * Real.log 2 := by
  have ha := a.den_pos
  have hb := b.den_pos
  rw [ratSign, sign_iff, Rat.cast_def, Rat.cast_def]
  push_cast
  field_simp
  ring_nf

/-- Exact sign of x + y v. -/
def slow (x y : ℚ) : Bool := ratSign ((4 + 2/3 - 0.02500121/3)*x + y) (2*x)

theorem slow_iff (x y : ℚ) : slow x y = true ↔ 0 ≤ (x:ℝ) + y*v := by
  have hp := Real.log_pos (show 1 < Real.sqrt 5 - 1 by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5])
  have hv : 0 < 2*γ + 2/3 - 0.02500121/3 := by linarith [gamma_bounds.1]
  rw [slow, ratSign_iff, v]
  conv_rhs =>
    rw [← mul_nonneg_iff_of_pos_right hv, add_mul, mul_assoc, inv_mul_cancel₀ hv.ne',
      mul_one, ← mul_nonneg_iff_of_pos_right hp]
  push_cast
  apply iff_of_eq
  congr 1
  field_simp
  ring

def lo (x y : ℚ) := x + y * (if 0 ≤ y then 0.0892900844141478458 else 0.0892900844141478460)

theorem lo_le (x y : ℚ) : (lo x y : ℝ) ≤ (x : ℝ) + y*v := by
  unfold lo
  split
  · rename_i h
    have : (0 : ℝ) ≤ y := by exact_mod_cast h
    norm_num
    linarith [mul_le_mul_of_nonneg_left v_bounds.1.le this]
  · rename_i h
    have : (y : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    norm_num
    linarith [mul_le_mul_of_nonpos_left v_bounds.2.le this]

def nonnegTest (x y : ℚ) : Bool :=
  if 0 ≤ lo x y then true else if 0 < lo (-x) (-y) then false else slow x y

theorem test_iff (x y : ℚ) : nonnegTest x y = true ↔ 0 ≤ (x:ℝ) + y*v := by
  unfold nonnegTest
  split
  · rename_i h
    exact iff_of_true rfl (le_trans (by exact_mod_cast h) (lo_le x y))
  split
  · rename_i h
    have hx : (0:ℝ) < lo (-x) (-y) := by exact_mod_cast h
    have := lo_le (-x) (-y)
    push_cast at this
    exact iff_of_false (by decide) (by linarith)
  exact slow_iff _ _

/-- A rational affine function evaluated at the fixed schedule parameter v. -/
structure Affine where
  x : ℚ
  y : ℚ
  deriving Repr

namespace Affine

def unit : Affine := ⟨1, 0⟩
def coeff (q : ℚ) : Affine := ⟨0,q⟩
def mul (q : ℚ) (p : Affine) : Affine := ⟨q*p.x, q*p.y⟩
instance : Add Affine := ⟨fun p q => ⟨p.x+q.x, p.y+q.y⟩⟩
instance : Sub Affine := ⟨fun p q => ⟨p.x-q.x, p.y-q.y⟩⟩
instance : Zero Affine := ⟨⟨0,0⟩⟩

noncomputable def eval (p : Affine) : ℝ := p.x + p.y*v

@[simp] theorem eval_unit : unit.eval = 1 := by simp [unit, eval]
@[simp] theorem eval_coeff (q : ℚ) : (coeff q).eval = v * q := by simp [coeff, eval, mul_comm]
@[simp] theorem eval_mul (q : ℚ) (p : Affine) : (mul q p).eval = q * p.eval := by
  simp [mul, eval, mul_add, mul_assoc]
@[simp] theorem eval_zero : eval 0 = 0 := by change ((0:ℚ) : ℝ) + (0:ℚ)*v = 0; simp
@[simp] theorem eval_add (p q : Affine) : (p+q).eval = p.eval + q.eval := by
  change (((p.x+q.x:ℚ) : ℝ) + (p.y+q.y:ℚ)*v) = _
  unfold eval
  push_cast
  ring
@[simp] theorem eval_sub (p q : Affine) : (p-q).eval = p.eval - q.eval := by
  change (((p.x-q.x:ℚ) : ℝ) + (p.y-q.y:ℚ)*v) = _
  unfold eval
  push_cast
  ring

def pos (p : Affine) : Bool := !(nonnegTest (-p.x) (-p.y))

@[simp] theorem pos_iff (p : Affine) : p.pos = true ↔ 0 < p.eval := by
  rw [pos, Bool.not_eq_true', ← Bool.not_eq_true, test_iff, eval]
  push_cast
  constructor <;> intro h <;> linarith

def clip (p : Affine) : Affine := if p.pos then p else 0

@[simp] theorem eval_clip (p : Affine) : p.clip.eval = max p.eval 0 := by
  unfold clip
  simp only [pos_iff]
  split
  · rename_i h; exact (max_eq_left h.le).symm
  · rename_i h; rw [eval_zero, max_eq_right (not_lt.mp h)]

def below (p : Affine) (i : ℕ) : Bool := nonnegTest (p.x-i) p.y

theorem below_iff (p : Affine) (i : ℕ) : p.below i = true ↔ (i:ℝ) ≤ p.eval := by
  rw [below, test_iff, eval]
  push_cast
  constructor <;> intro h <;> linarith

def bound (p : Affine) : ℕ := ⌊-lo (-p.x) (-p.y)⌋₊

theorem floor_le_bound (p : Affine) : ⌊p.eval⌋₊ ≤ p.bound := by
  have h := lo_le (-p.x) (-p.y)
  push_cast at h
  have hu : p.eval ≤ ((-lo (-p.x) (-p.y) : ℚ) : ℝ) := by
    rw [eval, Rat.cast_neg]; linarith
  by_cases h0 : 0 ≤ p.eval
  · have hl := (Nat.floor_le h0).trans hu
    apply Nat.le_floor
    exact_mod_cast hl
  · rw [Nat.floor_of_nonpos (not_le.mp h0).le]
    exact Nat.zero_le _

def down (p : Affine) : ℕ :=
  Nat.findGreatest (fun i => p.below i = true) p.bound

theorem down_eq (p : Affine) : p.down = ⌊p.eval⌋₊ := by
  by_cases h : 0 ≤ p.eval
  · have hh := (p.below_iff _).mpr (Nat.floor_le h)
    exact le_antisymm (Nat.le_floor ((p.below_iff _).mp
      (Nat.findGreatest_spec (P := fun i => p.below i = true) p.floor_le_bound hh))) (Nat.le_findGreatest (P := fun i => p.below i = true) p.floor_le_bound hh)
  · rw [Nat.floor_of_nonpos (not_le.mp h).le]
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro i _ _ hi
    exact h ((Nat.cast_nonneg _).trans ((p.below_iff _).mp hi))

end Affine
end ExplicitMajority.Schedule.Exact
