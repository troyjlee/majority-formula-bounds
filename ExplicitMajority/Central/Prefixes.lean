import ExplicitMajority.Central.Ordinary

/-!
# Ordinary sources described by mixed prefixes
-/

namespace ExplicitMajority.Central

open Finset Mixer Routing Global.Reader

variable {r H lo hi s : ℕ} {σ : Graph r} {z : ℤ}

def Prefixes (σ : Graph r) (H s : ℕ) (y : Fin (r*H) → ℕ) (z : ℤ) :=
  ∃ a : Fin H → Fin r → ℕ, (∀ e j, a e j ≤ 2^s) ∧ (∀ e f, distance (a e) (a f) ≤ z) ∧
    ∀ e k, y (finProdFinEquiv (k,e)) = shuffle (rowPerm σ s) (a e) k

theorem prefixes {ρ : ℕ → ℕ} (hr : ∀ q, lo ≤ q → q < hi → ρ q = q-lo)
    (hs : hi ≤ 2^s) {A F : Fin (r*H) → ℤ} (ha : Close (r := r) (H := H) A z)
    (hf : ∀ j, (F j).natAbs ≤ lo) (h : Bool) :
    Prefixes σ H s (pile (parallel H (rowPerm σ s ∘ ρ)) lo hi A F h) z := by
  refine ⟨stripLen lo hi h A, fun e j => ?_, stripLen_dist lo hi h ha,
    fun e k => ordinary_pile _ hr A F hf h k e⟩
  exact (Nat.sub_le _ _).trans ((min_le_right _ _).trans hs)

theorem zero_prefixes (σ : Graph r) (H s : ℕ) : Prefixes σ H s (fun _ => 0) 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, ?_, ?_⟩
  · simp [distance]
  · simp [shuffle, mixCount]

theorem Prefixes.close {y : Fin (r*H) → ℕ} (h : Prefixes σ H s y z) :
    Close (r := r) (H := H) (fun j => y j) z := by
  obtain ⟨a,_,hd,he⟩ := h
  intro e f
  simp only [sectionAt, he]
  exact (nonexpansion _ (a e) (a f)).trans (hd e f)

theorem Prefixes.spread {y : Fin (r*H) → ℕ} (h : Prefixes σ H s y z) :
    Spread (r := r) (H := H) y z := by
  intro e f
  have he := (abs_sum_le_sum_abs (fun k => sectionAt (r := r) (fun j => (y j:ℤ)) e k -
    sectionAt (r := r) (fun j => (y j:ℤ)) f k) univ).trans (h.close e f)
  simp only [sectionAt, sum_sub_distrib, ← Nat.cast_sum] at he
  simp only [lane, ← Nat.cast_sum]
  exact_mod_cast he

def twoBands (s : ℕ) (a b : Fin r → ℕ) : Bands r where
  depth := s
  bits := s
  ordinary := 2
  special := 0
  start _ _ := 0
  len := ![a,b]
  anchor _ := 0
  lo := Fin.elim0
  hi := Fin.elim0
  left := Fin.elim0
  right := Fin.elim0

open Global.Scale

theorem two_valid {l : ℕ} (hs : s+1 ≤ 7*T l) {a b : Fin r → ℕ}
    (ha : ∀ j, a j ≤ 2^s) (hb : ∀ j, b j ≤ 2^s) : (twoBands s a b).Valid l := by
  have ht : 2 ≤ T l ^ 2 := (two_le_T l).trans (Nat.le_self_pow (by decide) _)
  refine ⟨le_rfl, ht, hs, fun _ => .inl (fun _ _ => rfl), ?_,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ha
  · exact hb

theorem two_mix (σ : Graph r) (s : ℕ) (a b : Fin r → ℕ) (k : Fin r) :
    (twoBands s a b).mixed σ k =
      shuffle (rowPerm σ s) a k + shuffle (rowPerm σ s) b k := by
  rw [Bands.mixed]
  erw [Fin.sum_univ_two, Fin.sum_univ_zero, add_zero]

theorem two_charge (σ : Graph r) (s : ℕ) (a b : Fin r → ℕ) :
    (twoBands s a b).charge = ∑ k, ((twoBands s a b).mixed σ k:ℝ) := by
  simp only [two_mix, Nat.cast_add, sum_add_distrib, ← Nat.cast_sum, shuffle, sum_mixCount]
  rw [Bands.charge]
  erw [Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, Nat.cast_sum, Nat.cast_sum]
  rfl

end ExplicitMajority.Central
