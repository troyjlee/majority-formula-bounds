import ExplicitMajority.Round.Marks

/-!
# Sharp side tails and drift before the first comparison

Only the first ⌊√l⌋ levels contribute to the first comparison. This is
a different cutoff from the one used for final readout.
-/

namespace ExplicitMajority

open Global Global.Scale Finset

namespace Side

variable {l r z t count : ℕ}

theorem two_le_H (hl : 4096 ≤ l) : 2 ≤ H l :=
  Nat.le_self_pow (by have := (h_bounds hl).1; omega) _

private theorem geometric (J H : ℕ) (hH : 2 ≤ H) (e : ℕ → ℕ)
    (he : ∀ i < t, e i * H^(i+1) ≤ J) :
    (∑ i ∈ range t, e i) * (H-1) ≤ J := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    have hs := ih (fun i => H * e (i+1)) (fun i hi => by
      rw [mul_comm H, mul_assoc, ← pow_succ']
      exact he (i+1) (by omega))
    rw [← mul_sum] at hs
    have h0 := he 0 (by omega)
    simp only [zero_add, pow_one] at h0
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H by omega)
    let u := ∑ i ∈ range t, e (i+1)
    calc
      _ = H*u*(H-1) + e 0*H*(H-1) := by unfold u; ring
      _ ≤ J + J*(H-1) := Nat.add_le_add hs (Nat.mul_le_mul_right _ h0)
      _ = H*J := by rw [add_comm, ← Nat.mul_succ, show (H-1).succ = H by omega, mul_comm]

theorem TailBudget.sharp (hb : TailBudget l r z count) (hl : 4096 ≤ l) :
    count * (U l * H l^z) * (H l-1) ≤ r*A l := by
  obtain ⟨t,e,rfl,he⟩ := hb
  rw [sum_mul]
  apply geometric _ _ (two_le_H hl)
  intro i hi
  rw [mul_assoc, mul_assoc, ← pow_add, ← add_assoc]
  exact he i hi

theorem D_le (hl : 4096 ≤ l) : D l ≤ H l ^ depth l := by
  rw [H, D, ← pow_mul, mul_comm (h l)]
  have := (h_bounds hl).2.2.1
  have := (depth_bounds hl).1
  have hh : root l ≤ depth l + 1 := root_le l
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Side

namespace Pool

open Side

variable {l r t : ℕ}

noncomputable def E (l r : ℕ) := r * (D l:ℝ)^(1-2*v)

theorem r_le_E (l r : ℕ) : (r:ℝ) ≤ E l r :=
  le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_le_D l) (by linarith [v_bounds.2]))

theorem J_le (l r : ℕ) : ((r*A l:ℕ):ℝ) ≤ E l r * D l := by
  have ha : (Schedule.Exact.Affine.mul 2
      (Schedule.Exact.Affine.unit - Schedule.Exact.Affine.coeff 1)).eval = 1-2*v+1 := by
    simp; ring
  have h := Schedule.Exact.dyadic_le l (show 0 ≤ _ from
    (show 0 ≤ 1-2*v+1 by linarith [v_bounds.2]).trans_eq ha.symm)
  rw [ha, Real.rpow_add (by have := one_le_D l; linarith : 0 < (D l:ℝ)), Real.rpow_one] at h
  rw [Nat.cast_mul, E, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

open Round

def used (l t : ℕ) := min (levels l t) (depth l)

def inside (b : Bool) (y : Fin (size l r t) → Bool) (z : ℕ) :=
  (univ.filter fun w => w.val < slots l r z ∧ marked b y w).card

theorem partition (b : Bool) (y : Fin (size l r t) → Bool) (z : ℕ) :
    inside b y z + beyond b y z =
      if b then highZeros (high l r t) y else lowOnes (high l r t) y := by
  cases b <;> simp only [inside, beyond, highZeros, lowOnes, Bool.false_eq_true, ite_false,
    ite_true, card_filter, ← sum_add_distrib] <;> apply sum_congr rfl <;> intro w _ <;>
    cases hh : high l r t w <;> cases hy : y w <;> simp [marked, hh, hy] <;> split_ifs <;> omega

theorem inside_sum (b : Bool) (y : Fin (size l r t) → Bool) (z : ℕ) :
    inside b y z = inside b y 0 + ∑ i : Fin z, Round.marks b y i.val := by
  have hh := beyond_sum b y 0 z
  simp only [zero_add, ← Fin.sum_univ_eq_sum_range] at hh
  have h := (partition b y 0).trans (partition b y z).symm
  omega

theorem omitted (hl : 4096 ≤ l) (b : Bool) (y : Fin (size l r t) → Bool) (hs : SideBounds y) :
    (beyond b y (used l t):ℝ) ≤ E l r := by
  have hh := (tail b y hs (depth l)).sharp hl
  apply le_of_mul_le_mul_right _ (by have := one_le_D l; linarith : 0 < (D l:ℝ))
  refine le_trans ?_ (J_le l r)
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [mul_assoc] at hh
  refine le_trans (Nat.mul_le_mul_left _ ?_) hh
  exact (D_le hl).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
    (Nat.le_mul_of_pos_right _ (by have := two_le_H hl; omega)))

/-- The signed drift is at most 2E. The two omitted counts have opposite signs. -/
theorem drift (hl : 4096 ≤ l) (y : Fin (size l r t) → Bool) (hs : SideBounds y)
    (hd : |signedDiff (high l r t) y| ≤ r) :
    |(inside false y (used l t):ℝ) - inside true y (used l t)| ≤ 2*E l r := by
  have hh : |(lowOnes (high l r t) y:ℝ) - highZeros (high l r t) y| ≤ r := by
    unfold signedDiff at hd
    exact_mod_cast hd
  have h1 := partition false y (used l t)
  have h2 := partition true y (used l t)
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  rw [← h1, ← h2, Nat.cast_add, Nat.cast_add, abs_le] at hh
  rw [abs_le]
  have ho := omitted hl true y hs
  have hp := omitted hl false y hs
  have := r_le_E l r
  have := Nat.cast_nonneg (α := ℝ) (beyond true y (used l t))
  have := Nat.cast_nonneg (α := ℝ) (beyond false y (used l t))
  constructor <;> linarith

end Pool
end ExplicitMajority
