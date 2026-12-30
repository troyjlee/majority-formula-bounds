import ExplicitMajority.Formula.Simplify
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# The deterministic search for small gates

Manuscript, end of the proof of Lemma 4: "Each formula just shown to exist can be found by
enumerating binary trees, labels and constants in order of size and testing the truth table".

* `Formula.bySize atoms n` lists every formula with exactly `n` nodes whose leaves are drawn from
  `atoms` (`Formula.mem_bySize`).
* `candidates vars L` lists the formulas with at most `2L + 1` nodes over the variables `vars`
  and the two constants. By `Formula.size_le_of_normal`, they include the constant simplification
  of every formula with at most `L` leaves.
* `smallestFormula vars hvars g h` searches `L = 0, 1, 2, …` and returns the first candidate with
  at most `L` leaves whose truth table is `g`. It computes `g` (`eval_smallestFormula`) and has at
  most as many leaves as any formula computing `g` (`leaves_smallestFormula_le`). The argument
  `h`, that some formula computes `g`, only proves that the search stops.

The search is a computable function. Its running time is not analysed here; the plan's printer
bound accounts for it.
-/

namespace ExplicitMajority

open Formula

namespace Formula

variable {α : Type*}

/-- Every formula with exactly `n` nodes whose leaves are drawn from `atoms`. -/
def bySize (atoms : List (Formula α)) : ℕ → List (Formula α)
  | 0 => []
  | 1 => atoms
  | n + 2 => (List.finRange n).flatMap fun i =>
      (bySize atoms (i.val + 1)).flatMap fun f =>
        (bySize atoms (n - i.val)).flatMap fun g => [Formula.and f g, Formula.or f g]
termination_by n => n
decreasing_by
  all_goals
    have := i.isLt
    omega

theorem one_le_size (f : Formula α) : 1 ≤ f.size := by
  cases f <;> simp

theorem mem_bySize {atoms : List (Formula α)} (hvar : ∀ i, Formula.var i ∈ atoms)
    (hconst : ∀ b, Formula.const b ∈ atoms) : ∀ f : Formula α, f ∈ bySize atoms f.size
  | .var i => by
    rw [size, bySize]
    exact hvar i
  | .const b => by
    rw [size, bySize]
    exact hconst b
  | .and f g => by
    have hf := mem_bySize hvar hconst f
    have hg := mem_bySize hvar hconst g
    have h1 := one_le_size f
    have h2 := one_le_size g
    obtain ⟨n, hn⟩ : ∃ n, f.size + g.size + 1 = n + 2 := ⟨f.size + g.size - 1, by omega⟩
    rw [size, hn, bySize]
    refine List.mem_flatMap.mpr ⟨⟨f.size - 1, by omega⟩, List.mem_finRange _, ?_⟩
    refine List.mem_flatMap.mpr ⟨f, ?_, List.mem_flatMap.mpr ⟨g, ?_, by simp⟩⟩
    · rw [show f.size - 1 + 1 = f.size by omega]
      exact hf
    · rw [show n - (f.size - 1) = g.size by omega]
      exact hg
  | .or f g => by
    have hf := mem_bySize hvar hconst f
    have hg := mem_bySize hvar hconst g
    have h1 := one_le_size f
    have h2 := one_le_size g
    obtain ⟨n, hn⟩ : ∃ n, f.size + g.size + 1 = n + 2 := ⟨f.size + g.size - 1, by omega⟩
    rw [size, hn, bySize]
    refine List.mem_flatMap.mpr ⟨⟨f.size - 1, by omega⟩, List.mem_finRange _, ?_⟩
    refine List.mem_flatMap.mpr ⟨f, ?_, List.mem_flatMap.mpr ⟨g, ?_, by simp⟩⟩
    · rw [show f.size - 1 + 1 = f.size by omega]
      exact hf
    · rw [show n - (f.size - 1) = g.size by omega]
      exact hg

end Formula

variable {α : Type*}

/-- The leaves a candidate may use: the variables `vars` and the two constants. -/
def atomsOf (vars : List α) : List (Formula α) :=
  vars.map Formula.var ++ [Formula.const false, Formula.const true]

/-- The candidates with at most `2L + 1` nodes. -/
def candidates (vars : List α) (L : ℕ) : List (Formula α) :=
  (List.range (2 * L + 2)).flatMap (bySize (atomsOf vars))

theorem mem_candidates {vars : List α} (hvars : ∀ a, a ∈ vars) {f : Formula α} {L : ℕ}
    (h : f.size ≤ 2 * L + 1) : f ∈ candidates vars L := by
  refine List.mem_flatMap.mpr ⟨f.size, List.mem_range.mpr (by omega), ?_⟩
  refine mem_bySize (fun i => ?_) (fun b => ?_) f
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hvars i, rfl⟩)
  · refine List.mem_append_right _ ?_
    cases b <;> simp

variable [Fintype α] [DecidableEq α]

/-- The first candidate with at most `L` leaves whose truth table is `g`. -/
def findWithin (vars : List α) (g : (α → Bool) → Bool) (L : ℕ) : Option (Formula α) :=
  (candidates vars L).find? fun f => decide (f.leaves ≤ L ∧ ∀ x, f.eval x = g x)

theorem findWithin_isSome {vars : List α} (hvars : ∀ a, a ∈ vars) {g : (α → Bool) → Bool}
    {f : Formula α} (hf : ∀ x, f.eval x = g x) : (findWithin vars g f.leaves).isSome := by
  rw [findWithin, List.find?_isSome]
  refine ⟨f.simplify, mem_candidates hvars ?_, ?_⟩
  · exact (size_le_of_normal (normal_simplify f)).trans (by
      have := leaves_simplify_le f
      omega)
  · simp only [decide_eq_true_eq, eval_simplify, hf, implies_true, and_true]
    exact leaves_simplify_le f

theorem exists_findWithin {vars : List α} (hvars : ∀ a, a ∈ vars) {g : (α → Bool) → Bool}
    (h : ∃ f : Formula α, ∀ x, f.eval x = g x) : ∃ L, (findWithin vars g L).isSome := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.leaves, findWithin_isSome hvars hf⟩

/-- **The deterministic search.** The first formula, in order of `L` and then of the
enumeration, with at most `L` leaves whose truth table is `g`. -/
def smallestFormula (vars : List α) (hvars : ∀ a, a ∈ vars) (g : (α → Bool) → Bool)
    (h : ∃ f : Formula α, ∀ x, f.eval x = g x) : Formula α :=
  (findWithin vars g (Nat.find (exists_findWithin hvars h))).get
    (Nat.find_spec (exists_findWithin hvars h))

theorem smallestFormula_spec (vars : List α) (hvars : ∀ a, a ∈ vars) (g : (α → Bool) → Bool)
    (h : ∃ f : Formula α, ∀ x, f.eval x = g x) :
    (smallestFormula vars hvars g h).leaves ≤ Nat.find (exists_findWithin hvars h) ∧
      ∀ x, (smallestFormula vars hvars g h).eval x = g x := by
  have hs : (candidates vars (Nat.find (exists_findWithin hvars h))).find?
      (fun f => decide (f.leaves ≤ Nat.find (exists_findWithin hvars h) ∧ ∀ x, f.eval x = g x)) =
        some (smallestFormula vars hvars g h) :=
    Option.get_mem (Nat.find_spec (exists_findWithin hvars h))
  have h2 := List.find?_some hs
  exact of_decide_eq_true h2

/-- The search returns a formula computing `g`. -/
theorem eval_smallestFormula (vars : List α) (hvars : ∀ a, a ∈ vars) (g : (α → Bool) → Bool)
    (h : ∃ f : Formula α, ∀ x, f.eval x = g x) (x : α → Bool) :
    (smallestFormula vars hvars g h).eval x = g x :=
  (smallestFormula_spec vars hvars g h).2 x

/-- The search returns a formula with at most as many leaves as any formula computing `g`. -/
theorem leaves_smallestFormula_le (vars : List α) (hvars : ∀ a, a ∈ vars)
    (g : (α → Bool) → Bool) (h : ∃ f : Formula α, ∀ x, f.eval x = g x) {f : Formula α}
    (hf : ∀ x, f.eval x = g x) : (smallestFormula vars hvars g h).leaves ≤ f.leaves :=
  (smallestFormula_spec vars hvars g h).1.trans (Nat.find_min' _ (findWithin_isSome hvars hf))

end ExplicitMajority
