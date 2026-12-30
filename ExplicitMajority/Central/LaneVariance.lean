import ExplicitMajority.Routing.Induction
import ExplicitMajority.Routing.Mixed

/-!
# From one lane to all columns, allowing changes of representative
-/

namespace ExplicitMajority.Central

open Finset Routing

variable {r H : ℕ}

noncomputable def variance (y : Fin r → ℝ) :=
  ∑ k, (y k - (∑ j, y j) / r)^2

noncomputable def lane (y : Fin (r*H) → ℕ) (e : Fin H) (k : Fin r) : ℝ :=
  y (finProdFinEquiv (k,e))

def Spread (y : Fin (r*H) → ℕ) (δ : ℝ) :=
  ∀ e f, |(∑ k, lane y e k) - ∑ k, lane y f k| ≤ δ

theorem across {y : Fin (r*H) → ℕ} (hr : 0 < r) {δ : ℝ} (hy : Spread y δ) :
    sqDev y (meanQ y) ≤ (∑ e, variance (lane y e)) + H * δ^2 / r := by
  let w := fun k e => lane y e k
  have he (g : ℝ → ℝ) :
      (∑ j, g (y j)) = ∑ k, ∑ e, g (w k e) := by
    rw [← finProdFinEquiv.sum_comp (fun j => g (y j)), Fintype.sum_prod_type]
    rfl
  have hp := lane_var_eq w
  rw [Fintype.card_fin, Fintype.card_fin] at hp
  rw [sqDev, meanQ_cast, Fintype.card_fin, Nat.cast_mul, he (fun x => x),
    he (fun x => (x - (∑ k, ∑ e, w k e) / ((r:ℝ)*H))^2), hp]
  have hb := lane_between_le (fun e => ∑ k, w k e) (N := (r:ℝ)) (by positivity) hy
  rw [Fintype.card_fin, sum_comm (f := fun e k => w k e)] at hb
  exact add_le_add le_rfl hb

theorem perturb (y z : Fin r → ℝ) :
    variance y ≤ 2 * variance z + 2 * ∑ k, (y k - z k)^2 := by
  let b := (∑ j, z j) / r
  have hv := sum_sq_sub_const y b
  rw [Fintype.card_fin] at hv
  refine (show variance y ≤ ∑ k, (y k - b)^2 from
    hv.ge.trans' (le_add_of_nonneg_right (by positivity))).trans ?_
  unfold variance
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  change (y k - b)^2 ≤ 2*(z k - b)^2 + 2*(y k - z k)^2
  nlinarith [sq_nonneg (y k - 2*z k + b)]

/-- The representative error can be charged by height times total
Hamming distance, before any centering. -/
theorem replacement (y z : Fin r → ℝ) {B : ℝ} (h : ∀ k, |y k - z k| ≤ B) :
    (∑ k, (y k - z k)^2) ≤ B * ∑ k, |y k - z k| := by
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (h k) (abs_nonneg _)

end ExplicitMajority.Central
