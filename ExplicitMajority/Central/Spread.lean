import ExplicitMajority.Central.Distance

/-!
# Corner distance after mixing the paired lists and the waiting strip
-/

namespace ExplicitMajority.Central

open Finset Mixer Pool Routing

variable {r H η : ℕ}

def runLen (w : ℕ) (h : Bool) (a b : ℤ) :=
  highEnd w h a b - lowEnd w a b

theorem runLen_eq (w : ℕ) (h : Bool) (a b : ℤ) :
    runLen w h a b = if h then (min (-b).toNat w) - a.toNat else
      (min a.toNat w) - (-b).toNat := by
  unfold runLen highEnd lowEnd
  split <;> omega

theorem runLen_dist (w : ℕ) (h : Bool) (a b c d : ℤ) :
    |(runLen w h a b : ℤ) - runLen w h c d| ≤ |a-c| + |b-d| := by
  rw [runLen_eq, runLen_eq]
  simp only [abs_eq_max_neg]
  split <;> omega

theorem pair_dist (w : ℕ) (h : Bool) (π : ℕ → Equiv.Perm (Fin r)) {A F : Fin (r*H) → ℤ}
    (ha : Close (r := r) (H := H) A (2*r)) (hf : Close (r := r) (H := H) F (2*r))
    (e f : Fin H) :
    |((∑ k, rowPair π w h (sectionAt A e) (sectionAt F e) k:ℕ):ℤ) -
      (∑ k, rowPair π w h (sectionAt A f) (sectionAt F f) k:ℕ)| ≤ 4*r := by
  rw [rowPair_total, rowPair_total, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := add_le_add (ha e f) (hf e f)
  rw [← sum_add_distrib, show (2:ℤ)*r+2*r = 4*r by ring] at hh
  exact (sum_le_sum fun _ _ => runLen_dist w h _ _ _ _).trans hh

theorem mixed_spread (w : ℕ) (h : Bool) (π : ℕ → Equiv.Perm (Fin r)) {A F : Fin (r*H) → ℤ}
    (ha : Close (r := r) (H := H) A (2*r)) (hf : Close (r := r) (H := H) F (2*r)) :
    Spread (r := r) (H := H) (pile (parallel H π) 0 w A F h) (8*r) := by
  intro e f
  simp only [lane, parallel_pile, Nat.cast_add, sum_add_distrib]
  have hu := pair_dist w h π ha hf e f
  have hv := pair_dist w h π hf ha e f
  have he : ∀ a b c d : ℤ, |a-c| ≤ 4*r → |b-d| ≤ 4*r → |a+b-(c+d)| ≤ 8*r :=
    by
      intro a b c d hu hv
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))
  exact_mod_cast he _ _ _ _ hu hv

theorem cyclic_spread (σ : Global.Reader.Graph r) (s : ℕ) (a : Fin r → ℕ) (h : Bool) :
    Spread (r := r) (H := 2^η) (fun j => cyclic σ s a
      (residue h (finProdFinEquiv.symm j).2) (finProdFinEquiv.symm j).1) r := by
  intro e f
  simp only [lane, Equiv.symm_apply_apply, ← Nat.cast_sum, cyclic_sum]
  have hl := lane_bounds a (residue h e)
  have hr := lane_bounds a (residue h f)
  have he : |(laneMass (2^η) a (residue h e):ℤ) - laneMass (2^η) a (residue h f)| ≤ r := by
    rw [abs_le]; omega
  exact_mod_cast he

theorem spread_add {u v : Fin (r*H) → ℕ} {a b : ℝ} (hu : Spread (r := r) (H := H) u a)
    (hv : Spread (r := r) (H := H) v b) :
    Spread (r := r) (H := H) (fun k => u k + v k) (a+b) := by
  intro e f
  simp only [lane, Nat.cast_add, sum_add_distrib]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hu e f) (hv e f))

end ExplicitMajority.Central
