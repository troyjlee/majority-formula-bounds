import ExplicitMajority.Central.Unpaired
import ExplicitMajority.Central.Profiles
import ExplicitMajority.Central.Corner
import ExplicitMajority.Central.Arrivals

/-!
# A sufficient band and lane description for all the later passes

The input to this reduction contains interval data, endpoint charges,
discrepancies and corner distances. It has no variance premises.
-/

namespace ExplicitMajority.Central

open Filter Routing Global.Scale Schedule.Exact Pool

variable {l r : ℕ}

structure Description (q K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ) (start : ℕ := 3) : Prop where
  main (i : ℕ) (hi : start ≤ i) (hm : i ≤ m l) (h : Bool) :
    let d := trace K R x y
    ∃ B : Fin (lanes l i) → Bands r, Fits (G r) l ((run K R x y i).main h)
      (scale l r i) (d.mass i + d.dev (i-1)) (gap q l r i) B
  aux (i : ℕ) (hi : start ≤ i) (hm : i ≤ m l) (he : i%2 = 0) (h : Bool) :
    let d := trace K R x y
    ∃ B : Fin (lanes l i) → Bands r, Fits (G r) l ((run K R x y i).aux h)
      (E l r) (d.cmass i) (gap q l r i) B

theorem later_of_description (q : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r : ℕ}, 0 < r →
    ∀ (G : Graphs), Good G → ∀ (K j : ℕ) (R : Routes l r) (x y : Fin r → ℕ),
    Description q K G R x y → Later (trace K R x y) l r j := by
  filter_upwards [main_gap q, aux_gap q, eventually_ge_atTop 4096] with l h1 h2 hl
  intro r hr G hg K j R x y h
  let d := trace K R x y
  have ht : (4096:ℝ) ≤ T l := by
    exact_mod_cast hl.trans (Nat.le_trans (Nat.le_add_right _ _) (base_le l))
  have ha : 0 ≤ E l r := (Nat.cast_nonneg _).trans (r_le_E l r)
  constructor
  · intro i hi hm
    obtain ⟨U,hu⟩ := h.main i hi hm false
    obtain ⟨V,hv⟩ := h.main i hi hm true
    have he := h1 hr (show 2 ≤ i by omega) hm
    have hb : 0 ≤ d.dev (i-1) := Finset.sum_nonneg fun _ _ => by positivity
    have hc : 0 ≤ scale l r i := mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact pair_bound j ht hc (add_nonneg (d.mass_nonneg _) hb)
      (from_lanes ht hr (hg _ hr) he hu) (from_lanes ht hr (hg _ hr) he hv)
  · intro i hi hm
    by_cases he : i%2 = 0
    · obtain ⟨U,hu⟩ := h.aux i hi hm he false
      obtain ⟨V,hv⟩ := h.aux i hi hm he true
      have hw := h2 hr (show 2 ≤ i by omega) he
      exact pair_bound j ht ha (d.cmass_nonneg i)
        (from_lanes ht hr (hg _ hr) hw hu) (from_lanes ht hr (hg _ hr) hw hv)
    · obtain ⟨hc,hv⟩ := odd_empty K R x y (show 2 ≤ i by omega) hm he
      rw [hc, hv]
      positivity

end ExplicitMajority.Central
