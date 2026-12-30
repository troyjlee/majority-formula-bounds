import MajorityLower.Total

/-! The normalized square inequality. -/
namespace MajorityLower
noncomputable section
variable {v t x y : ℝ}

def bonus (A B c : ℝ) :=
  if A ≤ 3*B ∧ B ≤ 3*A then lam*c*(B^(r-1)+A^(r-1)) else 0

def covered (a b c A B H x y : ℝ) : Prop :=
  rho^2 * (H^q-A^q-B^q) ≤
    a*b * (share B x y + share A y x + θ * (gain A H x / b + gain B H y / a) +
      bonus A B c)

theorem bonus_nn {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ t) : 0 ≤ bonus A B t := by
  unfold bonus
  split
  · exact mul_nonneg (mul_nonneg lam_nn ht)
      (add_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg ha _))
  · exact le_rfl

theorem bonus_lower (hv : 0 ≤ v) (hv' : v ≤ 1/2) (ht : 0 ≤ t) :
    rho^2*(247/1000)*t ≤ bonus (1+v) (1-v) t := by
  have e := symP_neg (d := r-1) (by norm_num [r]) le_rfl hv (by linarith)
  rw [symP_zero] at e
  unfold symP at e
  unfold bonus
  rw [ite_eq_left (by constructor <;> linarith)]
  unfold rho lam
  linarith only [mul_le_mul_of_nonneg_left e ht,ht]

theorem normalized (hv : 0 ≤ v) (ht : 0 ≤ t) (hvt : v < 1-t) (hx : 0 < x) (hy : 0 < y) :
    covered (1+v-t) (1-v-t) t (1+v) (1-v) (2-t) x y := by
  have hv' : v < 1 := by linarith
  have hh : 1+v < 2-t := by linarith
  have hb := bonus_nn (by linarith : 0 ≤ 1+v) (by linarith : 0 ≤ 1-v) ht
  have hnn : 0 ≤ (1-t)^2-v^2 := by nlinarith
  have bridge {C : ℝ}
      (e : (2-t)^q-(1+v)^q-(1-v)^q ≤ ((1-t)^2-v^2)*C)
      (f : rho^2*C ≤ total v (2-t) x y + bonus (1+v) (1-v) t) :
      covered (1+v-t) (1-v-t) t (1+v) (1-v) (2-t) x y := by
    unfold covered
    unfold total G at f
    rw [show 2-t-(1+v)=1-v-t by ring, show 2-t-(1-v)=1+v-t by ring] at f
    refine (mul_le_mul_of_nonneg_left e (sq_nonneg rho)).trans ?_
    rw [show (1+v-t)*(1-v-t)=(1-t)^2-v^2 by ring, mul_left_comm]
    exact mul_le_mul_of_nonneg_left f hnn
  rcases le_total t (1/2) with ht'|ht'
  · have ep := payment_low hv hh (by linarith) (by linarith) hx hy
    rcases le_total v (1/2) with h|h
    · apply bridge (deficit_small hv ht hvt.le)
      linarith only [ep, bonus_lower hv h ht]
    · exact bridge (deficit_large h ht hvt.le) (ep.trans (le_add_of_nonneg_right hb))
  · exact bridge (deficit_high hv ht' hvt.le)
      ((payment_high hv hv' hh hx hy).trans (le_add_of_nonneg_right hb))

end
end MajorityLower
