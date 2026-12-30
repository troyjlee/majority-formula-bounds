import ExplicitMajority.Central.Run

/-!
# An odd receiver has no companion

At the penultimate cut the forward interval reaches the return cut.
The last scale U(m+1) is exactly zero, so both rounded cuts still agree.
-/

namespace ExplicitMajority.Central

open Routing Global.Scale Schedule Schedule.Exact

variable {l r : ℕ}

theorem unsplit {i : ℕ} (hi : 1 ≤ i) (hm : i < m l) (he : i%2 = 0) :
    mainCut l i = forward l i := by
  have hs : split l i = false := by simp [split, he]
  rw [mainCut, ite_eq_left ⟨hi,hm⟩, mainExp, hs, ite_eq_right (by decide), forward]
  split
  · rfl
  · have h : i+2 = m l+1 := by omega
    rw [returnCut, ite_eq_left hm, dyadic, dyadic, bits_eq, bits_eq, cut_eval, width_eval,
      W, h, U_last, sub_zero]

theorem odd_empty (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ)
    {i : ℕ} (hi : 2 ≤ i) (hm : i ≤ m l) (ho : i%2 ≠ 0) :
    let d := trace K R x y
    d.cmass i = 0 ∧ d.cvar i = 0 := by
  intro d
  have he : d.cmass i = 0 := by
    obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
    have hh : mainCut l (k+1) = forward l (k+1) := unsplit (by omega) (by omega) (by omega)
    simp only [d, Passes.cmass, trace, layout, run, advance, hh]
    simp [pile, marks]
  exact ⟨he, Passes.cvar_eq_zero he⟩

end ExplicitMajority.Central
