import ExplicitMajority.Central.RejoinDistance

/-!
# Mixing an ordinary band at full width

On an interval above the companion, only one of the two pairings
contributes on each sign. Resetting the row number makes the marked
positions a prefix in each sending column.
-/

namespace ExplicitMajority.Central

open Finset Routing Mixer

variable {r H lo hi : ℕ}

theorem above (π : ℕ → Equiv.Perm (Fin r)) (A F : Fin (r*H) → ℤ)
    (hf : ∀ j, (F j).natAbs ≤ lo) (h : Bool) (k : Fin (r*H)) (hi : ℕ) :
    pile (parallel H π) lo hi A F h k =
      ∑ j, ((Ico lo (min (signLength h (A j)) hi)).filter fun q =>
        parallel H π false h j q = k).card := by
  rw [pile]
  refine sum_congr rfl fun j _ => ?_
  have hF := hf j
  cases h
  · rw [marks_low, marks_low, max_eq_right (show (-(F j)).toNat ≤ lo by omega),
      Ico_eq_empty_of_le (show min (F j).toNat hi ≤ max (-(A j)).toNat lo by omega),
      filter_empty, card_empty, add_zero]
    rfl
  · rw [marks_high, marks_high, max_eq_right (show (F j).toNat ≤ lo by omega),
      Ico_eq_empty_of_le (show min (-(F j)).toNat hi ≤ max (A j).toNat lo by omega),
      filter_empty, card_empty, zero_add]
    rfl

theorem reset_rows (π : ℕ → Equiv.Perm (Fin r)) {ρ : ℕ → ℕ}
    (hr : ∀ q, lo ≤ q → q < hi → ρ q = q-lo) {b : ℕ} (hb : b ≤ hi) (j k : Fin r) :
    ((Ico lo b).filter fun q => π (ρ q) j = k).card =
      ((Ico 0 (0+(b-lo))).filter fun q => π q j = k).card := by
  apply card_nbij' (fun q => q-lo) (fun q => q+lo)
  · intro q hq
    simp only [mem_coe, mem_filter, mem_Ico] at hq ⊢
    rw [hr q hq.1.1 (by omega)] at hq
    exact ⟨⟨by omega,by omega⟩,hq.2⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_Ico] at hq ⊢
    rw [hr (q+lo) (by omega) (by omega), Nat.add_sub_cancel]
    exact ⟨⟨by omega,by omega⟩,hq.2⟩
  · exact fun _ h => Nat.sub_add_cancel (mem_Ico.mp (mem_filter.mp h).1).1
  · exact fun _ _ => Nat.add_sub_cancel _ _

def stripLen (lo hi : ℕ) (h : Bool) (A : Fin (r*H) → ℤ) (e : Fin H) (j : Fin r) :=
  min (signLength h (sectionAt A e j)) hi - lo

theorem ordinary_pile (π : ℕ → Equiv.Perm (Fin r)) {ρ : ℕ → ℕ}
    (hr : ∀ q, lo ≤ q → q < hi → ρ q = q-lo)
    (A F : Fin (r*H) → ℤ) (hf : ∀ j, (F j).natAbs ≤ lo)
    (h : Bool) (k : Fin r) (e : Fin H) :
    pile (parallel H (π ∘ ρ)) lo hi A F h (finProdFinEquiv (k,e)) =
      shuffle π (stripLen lo hi h A e) k := by
  rw [above _ A F hf, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, shuffle, mixCount]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single e]
  · simp only [parallel, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true,
      Function.comp_apply]
    exact reset_rows π hr (min_le_right _ _) j k
  · intro d _ hd
    simp [parallel, hd]
  · simp

theorem stripLen_dist (lo hi : ℕ) (h : Bool) {A : Fin (r*H) → ℤ}
    {z : ℤ} (ha : Close (r := r) (H := H) A z) (e f : Fin H) :
    distance (stripLen lo hi h A e) (stripLen lo hi h A f) ≤ z := by
  refine le_trans ?_ (ha e f)
  refine sum_le_sum fun j _ => ?_
  unfold stripLen signLength
  simp only [abs_eq_max_neg]
  split <;> omega

end ExplicitMajority.Central
