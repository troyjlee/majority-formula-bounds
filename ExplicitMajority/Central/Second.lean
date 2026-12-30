import ExplicitMajority.Central.FirstEdge

/-!
# The main and companion variances at pass two
-/

namespace ExplicitMajority.Central

open Finset Routing Schedule.Exact Pool

variable {l r : ℕ} (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ)

theorem second_main (h : Bool) :
    (run K (install G R) x y 2).main h =
      pile (firstEdge l r G) 0 (mainCut l 1) ((seed l x y).A (common K l 1)) (fun _ => 0) h := by
  funext k
  rw [run, advance, run, run]
  have h0 : forward l 0 = returnCut l 0 := by simp [forward]
  simp only [h0, empty_pile, add_zero]
  rfl

theorem second_aux (h : Bool) :
    (run K (install G R) x y 2).aux h =
      pile (firstEdge l r G) (mainCut l 1) (forward l 1)
        ((seed l x y).A (common K l 1)) (fun _ => 0) h := by
  rw [run, advance, run, run]
  rfl

theorem second (hr : 0 < r) (hg : Good G) :
    let d := trace K (install G R) x y
    d.var 2 ≤ factor l * d.mass 2 ∧ d.cvar 2 ≤ factor l * d.cmass 2 := by
  have hm (h : Bool) :
      centered ((run K (install G R) x y 2).main h) ≤
        factor l * ∑ k, ((run K (install G R) x y 2).main h k:ℝ) := by
    rw [second_main]
    exact first_variance G hr hg (cuts l 1).1
      (fun q _ hq => by rw [firstRow, ite_eq_left hq, Nat.sub_zero]) _ h
  have ha (h : Bool) :
      centered ((run K (install G R) x y 2).aux h) ≤
        factor l * ∑ k, ((run K (install G R) x y 2).aux h k:ℝ) := by
    rw [second_aux]
    exact first_variance G hr hg le_rfl
      (fun q hq _ => by rw [firstRow, ite_eq_right (not_lt.mpr hq)]) _ h
  simp only [Passes.mass, Passes.cmass, sum_add_distrib, mul_add]
  exact ⟨add_le_add (hm false) (hm true), add_le_add (ha false) (ha true)⟩

end ExplicitMajority.Central
