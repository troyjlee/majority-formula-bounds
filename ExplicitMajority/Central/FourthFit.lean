import ExplicitMajority.Central.Fourth
import ExplicitMajority.Central.Verified

/-!
# Discharging both band descriptions at pass four
-/

namespace ExplicitMajority.Central

open Filter Finset Pool Routing Global.Scale Schedule.Exact

variable {l r : ℕ}

theorem fourth_gap {q : ℕ} (hl : 4096 ≤ l) (hq : 1 ≤ q) (r : ℕ) :
    36*(r:ℝ) ≤ gap q l r 4 := by
  simpa using gap_constant hl hq r 4 36 (by decide)

theorem aux_le (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ) (h : Bool) (i : ℕ) :
    ∑ k, ((run K R x y i).aux h k:ℝ) ≤ (trace K R x y).cmass i := by
  simp only [Passes.cmass, trace, layout, sum_add_distrib]
  cases h
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

theorem extend_four (K q : ℕ) (hq : 1 ≤ q) :
    ∀ᶠ l : ℕ in atTop, ∀ {r : ℕ} (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ),
    Description q K G (throughFour G R) x y 5 → Description q K G (throughFour G R) x y 4 := by
  filter_upwards [waiting_prefixes K, eventually_ge_atTop 4096] with l hw hl
  intro r G R x y hy
  let d := trace K (throughFour G R) x y
  have he : 0 ≤ E l r := (Nat.cast_nonneg _).trans (r_le_E l r)
  have hg := fourth_gap hl hq r
  constructor
  · intro i hi hm h
    rcases hi.eq_or_lt with h4|h5
    · subst i
      have hu := outgoing_prefixes K G R x y (lo := 0) (cuts l 3).1
        (fun q _ hq => by rw [rowThree, ite_eq_left hq, Nat.sub_zero]) h
      have hd : 0 ≤ d.dev (4-1) := sum_nonneg fun _ _ => by positivity
      have hv : 0 ≤ scale l r 4 := mul_nonneg he (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hz : ((34*r:ℤ):ℝ) + ((2*r:ℤ):ℝ) ≤ gap q l r 4 := by push_cast; linarith
      have ha : (∑ k, ((run K (throughFour G R) x y 4).main h k:ℝ)) ≤ d.mass 4 + d.dev (4-1) :=
        (main_le _ _ _ _ _ _).trans (le_add_of_nonneg_right hd)
      rw [fourth_main] at ha ⊢
      exact two_fit (depth_le l) hu (hw G R x y h) hv hz ha
    · exact hy.main _ h5 hm h
  · intro i hi hm heven h
    rcases hi.eq_or_lt with h4|h5
    · subst i
      have hu := outgoing_prefixes K G R x y (lo := mainCut l 3) le_rfl
        (fun q hq _ => by rw [rowThree, ite_eq_right (not_lt.mpr hq)]) h
      have hz : ((34*r:ℤ):ℝ) ≤ gap q l r 4 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
      have ha := aux_le K (throughFour G R) x y h 4
      rw [fourth_aux] at ha ⊢
      exact one_fit (depth_le l) hu he hz ha
    · exact hy.aux _ h5 hm heven h

end ExplicitMajority.Central
