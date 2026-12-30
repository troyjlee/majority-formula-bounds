import ExplicitMajority.Central.FirstEdge

/-!
# Waiting strips are above the companion

At a split the receiver is even. The exponent gap between the next
forward cut and the companion cap is exactly 16c. This pays for
rounding and the full integer cap multiplier.
-/

namespace ExplicitMajority.Central

open Filter Routing Schedule Schedule.Exact Global Global.Scale

variable {l r j : ℕ}

theorem boost_room (K : ℕ) :
    ∀ᶠ l : ℕ in atTop, 2*(boost K l:ℝ) ≤ (D l:ℝ)^c l := by
  filter_upwards [loss_le (K+5) 2] with l h
  have ht : (2:ℝ) ≤ T l := by exact_mod_cast two_le_T l
  have he : 1 ≤ m l^2 := Nat.one_le_pow _ _ (by have := m_ge l; omega)
  rw [boost, Nat.cast_pow, mul_comm]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [← pow_succ]
  refine (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ T l) ?_).trans h
  rw [add_mul, add_mul]
  omega

theorem separation (hs : splitPass l j) :
    0 ≤ (secondExp l (j+1)).eval ∧
    (cutExp l (j+1)).eval = (secondExp l (j+1)).eval + 16*c l := by
  have hj : 1 ≤ j := by have := hs.1; omega
  have hu := (finite_schedule l).1.nonneg (j+2) (by omega) (by have := hs.2.1; omega)
  have hg := hs.2.2
  rw [second_eval, companionCap, Nat.add_sub_cancel, ite_eq_left hs, cut_eval, W]
  have he := U_step l (j+1) (by omega)
  rw [delta_even (j+1) (by have := hs.1; omega)] at he
  have hc := c_pos l
  constructor
  · linarith
  · unfold gain at hg ⊢
    rw [max_eq_left (by rcases lt_max_iff.mp hg with h|h <;> linarith)]
    linarith

theorem cap_before_wait (K : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ j, splitPass l j →
    companion K l (j+1) ≤ forward l (j+1) := by
  filter_upwards [boost_room K] with l hb
  intro j hs
  obtain ⟨hn,he⟩ := separation hs
  have hd : (0:ℝ) < D l := by linarith [one_le_D l]
  have hW : forward l (j+1) = dyadic l (cutExp l (j+1)) :=
    ite_eq_left ⟨by omega, hs.2.1⟩
  rw [hW]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [companion, Nat.cast_mul]
  refine le_trans ?_ (dyadic_ge l _)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), he, Real.rpow_add hd, mul_assoc, mul_comm _ 2]
  exact mul_le_mul (dyadic_le l hn) (hb.trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_D l) (by linarith [c_pos l])))
    (by positivity) (by positivity)

theorem no_companion (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ)
    (hj : 1 ≤ j) (hm : j+2 ≤ m l) (hn : ¬ splitPass l j) (k : Fin (columns l r (j+1))) :
    (run K R x y (j+1)).F (companion K l (j+1)) k = 0 := by
  have hs : split l j = false := Bool.eq_false_iff.mpr (mt (split_iff l j).mp hn)
  have hc : mainCut l j = forward l j := by
    rw [mainCut, ite_eq_left ⟨hj,by omega⟩, mainExp, hs, ite_eq_right (by decide),
      forward, ite_eq_left ⟨hj,hm⟩]
  cases j with
  | zero => omega
  | succ j => simp only [Sheet.F, run, advance, hc, empty_pile]; rfl

theorem waiting_main_only (K : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r : ℕ} (R : Routes l r)
    (x y : Fin r → ℕ) (j : ℕ), 1 ≤ j → j+3 ≤ m l →
    ∀ k, ((run K R x y (j+1)).F (companion K l (j+1)) k).natAbs ≤ forward l (j+1) := by
  filter_upwards [cap_before_wait K] with l h
  intro r R x y j hj hm k
  by_cases hs : splitPass l j
  · exact (natAbs_clipSigned_le _ _ _).trans (h j hs)
  · rw [no_companion K R x y hj (by omega) hs]
    exact Nat.zero_le _

end ExplicitMajority.Central
