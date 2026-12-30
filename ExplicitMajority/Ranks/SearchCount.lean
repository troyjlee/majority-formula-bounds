import ExplicitMajority.Global.GapGate
import ExplicitMajority.Global.Scales

/-!
# Size of the actual finite searches

Count the lists produced by bySize with multiplicity, including the failed leaf
budgets below the winning one. The truth-table bound charges every candidate on
every assignment for every node. This counts potential gate evaluations. A
machine implementation must also account for the cost of enumerating and storing
the candidates and computing the target bit.
-/

namespace ExplicitMajority

open Formula Filter Global.Scale

namespace Search

variable {α β : Type*}

theorem flatMap_bound (l : List α) (f : α → List β) {M : ℕ}
    (h : ∀ i ∈ l, (f i).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (h a (by simp))

theorem length_bySize (atoms : List (Formula α)) {N : ℕ} (ha : atoms.length ≤ N) (k : ℕ)
    (hk : k ≤ N) : (bySize atoms k).length ≤ (2*N)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [bySize]
    | 1 => rw [bySize, pow_one]; omega
    | k+2 =>
      rw [bySize]
      have ht (i : Fin k) :
          ((bySize atoms (i.val+1)).flatMap fun f => (bySize atoms (k-i.val)).flatMap
            fun g => [f.and g, f.or g]).length ≤ (2*N)^(k+1) * 2 := by
        have hi := i.isLt
        have hl := ih (i.val+1) (by omega) (by omega)
        have hr := ih (k-i.val) (by omega) (by omega)
        apply (flatMap_bound _ _ (M := (2*N)^(k-i.val) * 2) ?_).trans
        · apply (Nat.mul_le_mul_right _ hl).trans
          rw [← mul_assoc, ← pow_add, show i.val+1+(k-i.val) = k+1 by omega]
        · intro f _
          exact (flatMap_bound _ _ (M := 2) (by intros; exact le_rfl)).trans
            (Nat.mul_le_mul_right _ hr)
      apply (flatMap_bound _ _ (fun i _ => ht i)).trans
      rw [List.length_finRange, pow_succ _ (k+1)]
      calc
        _ ≤ N * ((2*N)^(k+1) * 2) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring

theorem size_bySize (atoms : List (Formula α)) (ha : ∀ f ∈ atoms, f.size = 1)
    (k : ℕ) {f : Formula α} (hf : f ∈ bySize atoms k) : f.size = k := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    match k with
    | 0 => simp [bySize] at hf
    | 1 => rw [bySize] at hf; exact ha _ hf
    | k+2 =>
      rw [bySize] at hf
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hf
      obtain ⟨a, ha', h⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, hb, hf⟩ := List.mem_flatMap.mp h
      have := i.isLt
      have h1 := ih (i.val+1) (by omega) ha'
      have h2 := ih (k-i.val) (by omega) hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp only [size] <;> omega

theorem size_candidate (vars : List α) {s : ℕ} {f : Formula α} (h : f ∈ candidates vars s) :
    f.size ≤ 2*s + 1 := by
  obtain ⟨k, hk, hf⟩ := List.mem_flatMap.mp h
  have hl := List.mem_range.mp hk
  rw [size_bySize _ _ k hf]
  · omega
  · intro a ha
    simp only [atomsOf, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with ⟨_, _, rfl⟩ | rfl | rfl <;> rfl

theorem candidate_count (vars : List α) {s N : ℕ} (hv : vars.length + 2 ≤ N)
    (hs : 2*s + 2 ≤ N) : (candidates vars s).length ≤ (2*N)^(N+1) := by
  have ha : (atomsOf vars).length ≤ N := by simpa [atomsOf] using hv
  unfold candidates
  apply (flatMap_bound _ _ (M := (2*N)^N) ?_).trans
  · rw [List.length_range, pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  · intro k hk
    have h := (List.mem_range.mp hk).le.trans hs
    exact (length_bySize _ ha k h).trans (Nat.pow_le_pow_right (by omega) h)

/-- An upper bound on candidate node evaluations, even if the search does not
short-circuit on the first counterexample to a truth table. -/
def volume (vars : List α) (s : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (s+1), (candidates vars k).length) * 2^vars.length * (2*s+2)

theorem volume_le (vars : List α) {s N : ℕ} (hv : vars.length + 2 ≤ N)
    (hs : 2*s+2 ≤ N) : volume vars s ≤ (2*N)^(2*N+3) := by
  have hsum : (∑ k ∈ Finset.range (s+1), (candidates vars k).length) ≤ (2*N)^(N+2) := by
    apply (Finset.sum_le_card_nsmul _ _ ((2*N)^(N+1)) ?_).trans
    · rw [smul_eq_mul, Finset.card_range, pow_succ' _ (N+1)]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro k hk
      have := Finset.mem_range.mp hk
      exact candidate_count vars hv (by omega)
  have hpow : 2^vars.length ≤ (2*N)^N :=
    (Nat.pow_le_pow_right (by decide) (show vars.length ≤ N by omega)).trans
      (Nat.pow_le_pow_left (by omega) _)
  apply (Nat.mul_le_mul (Nat.mul_le_mul hsum hpow) (show 2*s+2 ≤ 2*N by omega)).trans
  rw [← pow_add, ← pow_succ, show N+2+N+1 = 2*N+3 by omega]

theorem volume_exp (vars : List α) {s N : ℕ} (hv : vars.length + 2 ≤ N)
    (hs : 2*s+2 ≤ N) : (volume vars s : ℝ) ≤ Real.exp (10 * (N:ℝ)^2) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (volume_le vars hv hs)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have he : 2 * (N:ℝ) ≤ Real.exp (2*N) := by linarith [Real.add_one_le_exp (2*N)]
  apply h.trans
  apply (pow_le_pow_left₀ (by positivity) he _).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith

/-- Uniformly over polynomial-in-B variable counts and leaf budgets. -/
theorem volume_subpolynomial (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : Type*} (vars : List α) (s : ℕ), vars.length ≤ B n ^ k → s ≤ B n ^ k →
      (volume vars s : ℝ) ≤ (n : ℝ)^ε := by
  filter_upwards [search_subpolynomial (k*2) 160 (by norm_num) he] with n hn
  intro α vars s hv hs
  have hp : 0 < B n ^ k := Nat.pow_pos (by have := B_ge_two n; omega)
  apply (volume_exp vars (N := 4 * B n ^ k) (by omega) (by omega)).trans
  push_cast
  rw [pow_mul] at hn
  convert hn using 2
  ring

/-- The endpoint used by the actual deterministic search is exactly the leaf
count of its winning formula. -/
theorem stop_exact [Fintype α] [DecidableEq α] (vars : List α) (hv : ∀ i, i ∈ vars)
    (g : (α → Bool) → Bool) (h : ∃ f : Formula α, ∀ x, f.eval x = g x) :
    Nat.find (exists_findWithin hv h) = (smallestFormula vars hv g h).leaves :=
  le_antisymm (Nat.find_min' _ (findWithin_isSome hv (eval_smallestFormula vars hv g h)))
    (smallestFormula_spec vars hv g h).1

theorem stop_gap {q : ℕ} (hq : 0 < q) :
    Nat.find (Global.Reader.search_total hq) = (Global.Reader.gate q hq).leaves :=
  le_antisymm (Nat.find_min' _ (Global.Reader.search_success (Global.Reader.gate_spec hq).2))
    (Global.Reader.gate_spec hq).1

end Search

end ExplicitMajority
