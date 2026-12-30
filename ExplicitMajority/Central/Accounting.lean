import ExplicitMajority.Central.Run

/-!
# Exact arrivals, independently of the mixer and all size estimates
-/

namespace ExplicitMajority.Central

open Finset Routing Schedule.Exact

variable {l r : ℕ} (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ)

theorem received (i : ℕ) :
    let d := trace K R x y
    d.mass (i+2) + d.cmass (i+2) = d.fwd (i+1) + d.wait i ∧
    d.cmass (i+2) = d.surv (i+1) (d.Wm (i+1)) - d.surv (i+1) (d.W (i+1)) ∧
    d.signed (i+2) = d.sfwd (i+1) + d.swait i := by
  let d := trace K R x y
  let P := pile (R.now (i+1)) 0 (mainCut l (i+1)) (d.A (i+1)) (d.F (i+1))
  let Q := pile (R.now (i+1)) (mainCut l (i+1)) (forward l (i+1)) (d.A (i+1)) (d.F (i+1))
  let U := pile (R.later i) (forward l i) (returnCut l i) (d.A i) (d.F i)
  have hp : (∑ k, (P false k:ℝ)) + ∑ k, (P true k:ℝ) =
      d.surv (i+1) 0 - d.surv (i+1) (d.Wm (i+1)) :=
    pile_mass (R.now (i+1)) (d.A (i+1)) (d.F (i+1)) (Nat.zero_le _)
  have hq : (∑ k, (Q false k:ℝ)) + ∑ k, (Q true k:ℝ) =
      d.surv (i+1) (d.Wm (i+1)) - d.surv (i+1) (d.W (i+1)) :=
    pile_mass (R.now (i+1)) (d.A (i+1)) (d.F (i+1)) (cuts l (i+1)).1
  have hu : (∑ k, (U false k:ℝ)) + ∑ k, (U true k:ℝ) = d.wait i :=
    pile_mass (R.later i) (d.A i) (d.F i) (cuts l i).2
  have hp' : (∑ k, (P false k:ℝ)) - ∑ k, (P true k:ℝ) =
      d.ssurv (i+1) 0 - d.ssurv (i+1) (d.Wm (i+1)) :=
    pile_signed (R.now (i+1)) (d.A (i+1)) (d.F (i+1)) (Nat.zero_le _)
  have hq' : (∑ k, (Q false k:ℝ)) - ∑ k, (Q true k:ℝ) =
      d.ssurv (i+1) (d.Wm (i+1)) - d.ssurv (i+1) (d.W (i+1)) :=
    pile_signed (R.now (i+1)) (d.A (i+1)) (d.F (i+1)) (cuts l (i+1)).1
  have hu' : (∑ k, (U false k:ℝ)) - ∑ k, (U true k:ℝ) = d.swait i :=
    pile_signed (R.later i) (d.A i) (d.F i) (cuts l i).2
  have hm : d.mass (i+2) =
      ∑ k, (((P false k + U false k:ℕ):ℝ) + ((P true k + U true k:ℕ):ℝ)) := by
    simp only [Passes.mass, d, trace, layout, run]
    rfl
  have hc : d.cmass (i+2) = (∑ k, (Q false k:ℝ)) + ∑ k, (Q true k:ℝ) := by
    simp only [Passes.cmass, d, trace, layout, run, sum_add_distrib]
    rfl
  have hs : d.signed (i+2) = ∑ k, (((P false k + U false k:ℕ):ℝ) -
      ((P true k + U true k:ℕ):ℝ) + ((Q false k:ℝ) - Q true k)) := by
    simp only [Passes.signed, d, trace, layout, run]
    rfl
  simp only [Nat.cast_add, sum_add_distrib, sum_sub_distrib] at hm hs
  intro d'
  change d.mass _ + d.cmass _ = d.fwd _ + d.wait _ ∧ d.cmass _ = _ ∧ d.signed _ = _
  refine ⟨?_, hc.trans hq, ?_⟩
  · unfold Passes.fwd
    linarith
  · change d.signed (i+2) = d.sfwd (i+1) + d.swait i
    unfold Passes.sfwd
    linarith

end ExplicitMajority.Central
