import ExplicitMajority.Central.FineOrder
import ExplicitMajority.Central.Second
import ExplicitMajority.Central.Parallel

/-!
# Distances of the two clipped counts at pass two
-/

namespace ExplicitMajority.Central

open Finset Pool Routing Global.Reader Schedule.Exact Global.Scale

variable {l n r η s H lo hi : ℕ}

theorem pile_cyclic (p : Fin n ≃ Fin r) (σ : Graph r)
    {row : ℕ → ℕ} (hr : ∀ q, lo ≤ q → q < hi → row q = q-lo)
    (A : Fin n → ℤ) (h : Bool) (k : Fin r) (e : Fin (2^η)) :
    pile (deal p (Nat.two_pow_pos η) (mixerWalk σ η s) row) lo hi A (fun _ => 0) h
        (finProdFinEquiv (k,e)) =
      cyclic σ s (lengths p lo hi A h) (residue h e) k := by
  have he : orient r (2^η) h (k,residue h e) = finProdFinEquiv (k,e) := by
    cases h <;> simp [residue, orient]
  rw [← he, pile_fine p _ _ hr, cyclic_eq]

def Close (u : Fin (r*H) → ℤ) (d : ℤ) :=
  ∀ e f : Fin H, ∑ k, |sectionAt u e k - sectionAt u f k| ≤ d

theorem dealt_close (p : Fin n ≃ Fin r) (σ : Graph r) (η s : ℕ)
    {row : ℕ → ℕ} (hr : ∀ q, lo ≤ q → q < hi → row q = q-lo)
    (A : Fin n → ℤ) (h : Bool) :
    Close (r := r) (H := 2^η) (fun j =>
      pile (deal p (Nat.two_pow_pos η) (mixerWalk σ η s) row) lo hi A (fun _ => 0) h j) r := by
  intro e f
  simp only [sectionAt, pile_cyclic p σ hr]
  exact cyclic_distance σ _ _ _ _

theorem clip_distance (u v a b L : ℕ) :
    |clipSigned u v L - clipSigned a b L| ≤ |(u:ℤ)-a| + |(v:ℤ)-b| := by
  have hh (p q : ℕ) : |((min p L:ℕ):ℤ)-min q L| ≤ |(p:ℤ)-q| := by
    simp only [abs_eq_max_neg]
    omega
  rw [clipSigned, clipSigned, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hh _ _) (hh _ _))

theorem clip_close {u w : Fin (r*H) → ℕ} (L : ℕ)
    (hu : Close (r := r) (H := H) (fun j => u j) r)
    (hw : Close (r := r) (H := H) (fun j => w j) r) :
    Close (r := r) (H := H) (fun j => clipSigned (u j) (w j) L) (2*r) := by
  intro e f
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hu e f) (hw e f))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => clip_distance _ _ _ _ _

theorem second_close (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ) :
    let S := run K (install G R) x y 2
    Close (r := r) (H := lanes l 2) (S.A (common K l 2)) (2*r) ∧
    Close (r := r) (H := lanes l 2) (S.F (companion K l 2)) (2*r) := by
  let S := run K (install G R) x y 2
  have hm (h) : Close (r := r) (H := lanes l 2) (fun j => S.main h j) r := by
    unfold S
    rw [second_main]
    exact dealt_close (firstCol l r) (G r) (laneBits l) (l+root l)
      (fun q _ hq => by rw [firstRow, ite_eq_left hq, Nat.sub_zero]) _ h
  have ha (h) : Close (r := r) (H := lanes l 2) (fun j => S.aux h j) r := by
    unfold S
    rw [second_aux]
    exact dealt_close (firstCol l r) (G r) (laneBits l) (l+root l)
      (fun q hq _ => by rw [firstRow, ite_eq_right (not_lt.mpr hq)]) _ h
  exact ⟨clip_close _ (hm false) (hm true), clip_close _ (ha false) (ha true)⟩

end ExplicitMajority.Central
