import ExplicitMajority.Central.Second
import ExplicitMajority.Central.Accounting

/-!
# Reducing the signed induction to mixing at passes three and later
-/

namespace ExplicitMajority.Central

open Finset Routing Global.Scale Pool

variable {l r : ℕ}

/-- Only the two centered variance estimates, starting at the third pass. -/
structure Later (d : Passes) (l r j : ℕ) : Prop where
  main (i : ℕ) (hi : 3 ≤ i) (hm : i ≤ m l) :
    d.var i ≤ (T l:ℝ)^(j+12) * (d.mass i + d.dev (i-1)) + (T l:ℝ)^(j+12) * scale l r i
  aux (i : ℕ) (hi : 3 ≤ i) (hm : i ≤ m l) :
    d.cvar i ≤ (T l:ℝ)^(j+12) * d.cmass i + (T l:ℝ)^(j+12) * E l r

theorem arrivals (j K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ)
    (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G) :
    let d := trace K (install G R) x y
    Later d l r j → d.Arrivals (m l) ((T l:ℝ)^(j+12)) ((T l:ℝ)^(j+12)) (E l r) (scale l r) := by
  intro d h
  have he : 0 ≤ E l r := (Nat.cast_nonneg _).trans (r_le_E l r)
  have ha : 0 ≤ scale l r 2 := mul_nonneg he (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hf : factor l ≤ (T l:ℝ)^(j+12) :=
    (factor_le hl).trans (pow_le_pow_right₀ (by exact_mod_cast
      (show 1 ≤ T l by have := two_le_T l; omega)) (by omega))
  have h2 : d.var 2 ≤ factor l * d.mass 2 ∧ d.cvar 2 ≤ factor l * d.cmass 2 :=
    second K G R x y hr hg
  have hd : 0 ≤ d.dev 1 := sum_nonneg fun _ _ => by positivity
  constructor
  · rintro (_|i) hi _
    · omega
    exact (received K (install G R) x y i).1
  · rintro (_|i) hi _
    · omega
    exact (received K (install G R) x y i).2.1
  · rintro (_|i) hi _
    · omega
    exact (received K (install G R) x y i).2.2
  · intro i hi hm
    rcases hi.eq_or_lt with h'|h'
    · subst i
      refine h2.1.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact mul_le_mul hf (le_add_of_nonneg_right hd) (d.mass_nonneg _) (by positivity)
    · exact h.main _ h' hm
  · intro i hi hm
    rcases hi.eq_or_lt with h'|h'
    · subst i
      refine h2.2.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right hf (d.cmass_nonneg _)
    · exact h.aux _ h' hm

end ExplicitMajority.Central
