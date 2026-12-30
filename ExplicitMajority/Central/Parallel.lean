import ExplicitMajority.Central.Edge

/-!
# Mixing a paired band identically in every lane
-/

namespace ExplicitMajority.Central

open Finset Routing Mixer

variable {r H : ℕ}

def parallel (H : ℕ) (π : ℕ → Equiv.Perm (Fin r)) : Edge (r*H) (r*H) :=
  fun _ _ j q =>
    let p := finProdFinEquiv.symm j
    finProdFinEquiv (π q p.1, p.2)

def highEnd (w : ℕ) (h : Bool) (a b : ℤ) :=
  min (if h then (-b).toNat else a.toNat) w

def lowEnd (w : ℕ) (a b : ℤ) := min (min a.toNat (-b).toNat) w

theorem ends (w : ℕ) (h : Bool) (a b : ℤ) :
    lowEnd w a b ≤ highEnd w h a b ∧ highEnd w h a b ≤ w := by
  unfold lowEnd highEnd
  split <;> omega

theorem marks_ends (w : ℕ) (h : Bool) (a b : ℤ) :
    marks 0 w h a b = Ico (lowEnd w a b) (lowEnd w a b + (highEnd w h a b - lowEnd w a b)) := by
  cases h
  · rw [marks_low]
    ext q
    simp only [mem_Ico, lowEnd, highEnd, Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [marks_high]
    ext q
    simp only [mem_Ico, lowEnd, highEnd, ↓reduceIte]
    omega

def rowPair (π : ℕ → Equiv.Perm (Fin r)) (w : ℕ) (h : Bool) (A F : Fin r → ℤ) :=
  mixCount π (fun j => lowEnd w (A j) (F j))
    (fun j => highEnd w h (A j) (F j) - lowEnd w (A j) (F j))

def sectionAt {α : Type} (u : Fin (r*H) → α) (e : Fin H) (j : Fin r) :=
  u (finProdFinEquiv (j,e))

theorem parallel_pile (π : ℕ → Equiv.Perm (Fin r)) (w : ℕ) (h : Bool)
    (A F : Fin (r*H) → ℤ) (k : Fin r) (e : Fin H) :
    pile (parallel H π) 0 w A F h (finProdFinEquiv (k,e)) =
      rowPair π w h (sectionAt A e) (sectionAt F e) k +
      rowPair π w h (sectionAt F e) (sectionAt A e) k := by
  unfold pile rowPair mixCount
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single e]
  · simp only [parallel, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
      and_true, sectionAt, marks_ends]
  · intro f _ hf
    simp [parallel, hf]
  · simp

theorem rowPair_total (π : ℕ → Equiv.Perm (Fin r)) (w : ℕ) (h : Bool) (A F : Fin r → ℤ) :
    ∑ k, rowPair π w h A F k = ∑ j, (highEnd w h (A j) (F j) - lowEnd w (A j) (F j)) := by
  rw [rowPair, sum_mixCount]

end ExplicitMajority.Central
