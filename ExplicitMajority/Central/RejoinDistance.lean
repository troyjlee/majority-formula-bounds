import ExplicitMajority.Central.Third
import ExplicitMajority.Central.Nonexpansion

/-!
# A columnwise bound on the distance of two lanes after rejoining

Unlike a bound on lane totals, this estimate survives clipping the
individual columns at the next comparison.
-/

namespace ExplicitMajority.Central

open Finset Pool Routing Mixer Global.Scale Schedule.Exact

variable {r H l : ℕ}

theorem end_dist (w : ℕ) (h : Bool) (a b c d : ℤ) :
    |(highEnd w h a b:ℤ) - highEnd w h c d| ≤ |a-c| + |b-d| ∧
    |(lowEnd w a b:ℤ) - lowEnd w c d| ≤ |a-c| + |b-d| := by
  have hh : |(highEnd w h a b:ℤ) - highEnd w h c d| ≤ |a-c| + |b-d| := by
    unfold highEnd
    simp only [abs_eq_max_neg]
    split <;> omega
  exact ⟨hh,by unfold lowEnd; simp only [abs_eq_max_neg]; omega⟩

theorem row_distance (π : ℕ → Equiv.Perm (Fin r)) (w : ℕ) (h : Bool)
    {A F : Fin (r*H) → ℤ} (ha : Close (r := r) (H := H) A (2*r))
    (hf : Close (r := r) (H := H) F (2*r)) (e f : Fin H) :
    distance (rowPair π w h (sectionAt A e) (sectionAt F e))
      (rowPair π w h (sectionAt A f) (sectionAt F f)) ≤ 8*r := by
  have he (g : Fin H) (j) := (ends w h (sectionAt A g j) (sectionAt F g j)).1
  refine (interval_distance π (he e) (he f)).trans ?_
  have hh := add_le_add (ha e f) (hf e f)
  rw [← sum_add_distrib] at hh
  have hd (j) := end_dist w h (sectionAt A e j) (sectionAt F e j)
    (sectionAt A f j) (sectionAt F f j)
  refine (add_le_add ((sum_le_sum fun j _ => (hd j).1).trans hh)
    ((sum_le_sum fun j _ => (hd j).2).trans hh)).trans_eq ?_
  ring

theorem rejoin_distance (σ : Global.Reader.Graph r) (s w : ℕ) {η : ℕ}
    {A F : Fin (r*2^η) → ℤ} (d : Fin r → ℕ) (h : Bool)
    (ha : Close (r := r) (H := 2^η) A (2*r)) (hf : Close (r := r) (H := 2^η) F (2*r)) :
    Close (r := r) (H := 2^η) (fun k => rejoin σ η s w A F d h k) (17*r) := by
  intro e f
  change distance (fun k => rejoin σ η s w A F d h (finProdFinEquiv (k,e)))
    (fun k => rejoin σ η s w A F d h (finProdFinEquiv (k,f))) ≤ _
  simp only [rejoin, delayed, parallel_pile, Equiv.symm_apply_apply]
  refine (distance_add _ _ _ _).trans ?_
  refine (add_le_add ((distance_add _ _ _ _).trans
    (add_le_add (row_distance _ _ _ ha hf e f) (row_distance _ _ _ hf ha e f)))
    (cyclic_distance σ s d (residue h e) (residue h f))).trans_eq ?_
  ring

theorem third_close (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ) :
    let S := run K (early G R) x y 3
    Close (r := r) (H := lanes l 3) (S.A (common K l 3)) (34*r) := by
  intro S
  have hm (h : Bool) : Close (r := r) (H := lanes l 3) (fun j => S.main h j) (17*r) := by
    have he := third_main K G R x y h
    dsimp only at he
    unfold S
    rw [he]
    obtain ⟨ha,hf⟩ := second_close K G (front G R) x y
    exact rejoin_distance _ _ _ _ _ ha hf
  intro e f
  have hd := add_le_add (hm false e f) (hm true e f)
  rw [← sum_add_distrib] at hd
  exact (sum_le_sum fun _ _ => clip_distance _ _ _ _ _).trans (hd.trans_eq (by ring))

end ExplicitMajority.Central
