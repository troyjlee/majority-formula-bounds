import ExplicitMajority.Central.Run
import ExplicitMajority.Pool.Fine

/-!
# The cyclic deal on the first edge

Split the zero-based rows at the main cut. Each part starts a new
residue cycle. The lane orientation is reversed for high marks.
-/

namespace ExplicitMajority.Central

open Finset Pool Routing

variable {n r H lo hi : ℕ}

def orient (r H : ℕ) (h : Bool) : Fin r × Fin H ≃ Fin (r*H) :=
  (Equiv.prodCongr (Equiv.refl _) (if h then Fin.revPerm else Equiv.refl _)).trans finProdFinEquiv

def deal (e : Fin n ≃ Fin r) (hH : 0 < H) (π : ℕ → Equiv.Perm (Fin r))
    (row : ℕ → ℕ) : Edge n (r*H) :=
  fun _ h c q => orient r H h (π (row q) (e c), ⟨row q % H, Nat.mod_lt _ hH⟩)

def signLength (h : Bool) (A : ℤ) := if h then (-A).toNat else A.toNat

theorem single_pile (e : Fin n ≃ Fin r) (hH : 0 < H) (π : ℕ → Equiv.Perm (Fin r))
    (row : ℕ → ℕ) (lo hi : ℕ) (A : Fin n → ℤ) (h : Bool) (k : Fin (r*H)) :
    pile (deal e hH π row) lo hi A (fun _ => 0) h k =
      ∑ j, ((Ico lo (min (signLength h (A j)) hi)).filter fun q => deal e hH π row false h j q = k).card := by
  rw [pile]
  refine sum_congr rfl fun j _ => ?_
  cases h <;> simp only [marks_high, marks_low, signLength, Bool.false_eq_true, ↓reduceIte,
    neg_zero, Int.toNat_zero, zero_min, max_eq_right (Nat.zero_le _),
    Ico_eq_empty_of_le (Nat.zero_le _), filter_empty, card_empty, add_zero, zero_add]
  rfl

theorem shift_card (e : Fin n ≃ Fin r) (hH : 0 < H) (π : ℕ → Equiv.Perm (Fin r))
    {row : ℕ → ℕ} (hr : ∀ q, lo ≤ q → q < hi → row q = q-lo)
    {u : ℕ} (hu : u ≤ hi) (j : Fin n) (h : Bool) (k : Fin r) (a : Fin H) :
    ((Ico lo u).filter fun q => deal e hH π row false h j q = orient r H h (k,a)).card =
      ((Ico 0 (0+(u-lo))).filter fun q => q%H = a.val ∧ π q (e j) = k).card := by
  apply card_nbij' (fun q => q-lo) (fun q => q+lo)
  · intro q hq
    simp only [mem_coe, mem_filter, mem_Ico, deal, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
      Fin.ext_iff] at *
    rw [hr q hq.1.1 (by omega)] at hq
    exact ⟨⟨by omega, by omega⟩, hq.2.2, hq.2.1⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_Ico, deal, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
      Fin.ext_iff] at *
    rw [hr (q+lo) (by omega) (by omega), Nat.add_sub_cancel]
    exact ⟨⟨by omega, by omega⟩, hq.2.2, hq.2.1⟩
  · intro q hq
    exact Nat.sub_add_cancel (mem_Ico.mp (mem_filter.mp hq).1).1
  · intro q _
    exact Nat.add_sub_cancel _ _

def lengths (e : Fin n ≃ Fin r) (lo hi : ℕ) (A : Fin n → ℤ) (h : Bool) (j : Fin r) :=
  min (signLength h (A (e.symm j))) hi - lo

theorem pile_fine (e : Fin n ≃ Fin r) (hH : 0 < H) (π : ℕ → Equiv.Perm (Fin r))
    {row : ℕ → ℕ} (hr : ∀ q, lo ≤ q → q < hi → row q = q-lo)
    (A : Fin n → ℤ) (h : Bool) (k : Fin r) (a : Fin H) :
    pile (deal e hH π row) lo hi A (fun _ => 0) h (orient r H h (k,a)) =
      fine π H (lengths e lo hi A h) (finProdFinEquiv (k,a)) := by
  rw [single_pile]
  simp only [fine, Equiv.symm_apply_apply, laneCount]
  rw [← e.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  simp only [lengths, Equiv.symm_apply_apply]
  exact shift_card e hH π hr (min_le_right _ _) j h k a

end ExplicitMajority.Central
