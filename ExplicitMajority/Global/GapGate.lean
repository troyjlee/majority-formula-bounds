import ExplicitMajority.Ranks.Gates

/-!
# A computable small gate for the constant-density promise

The truth table is constrained only on weights at most 3q/8 and at least 5q/8.
Searching over all completions implicitly lets us use the quadratic Valiant bound.
-/

namespace ExplicitMajority.Global.Reader

open Formula

variable {q : ℕ}

def Good (f : Formula (Fin q)) : Prop :=
  ∀ x, (5*q ≤ 8 * weight x → f.eval x = true) ∧ (8 * weight x ≤ 3*q → f.eval x = false)

instance (f : Formula (Fin q)) : Decidable (Good f) := by unfold Good; infer_instance

def search (q s : ℕ) : Option (Formula (Fin q)) :=
  (candidates (List.finRange q) s).find? fun f => decide (f.leaves ≤ s ∧ Good f)

theorem search_success {f : Formula (Fin q)} (h : Good f) : (search q f.leaves).isSome := by
  rw [search, List.find?_isSome]
  refine ⟨f.simplify, mem_candidates (by simp) ?_, ?_⟩
  · exact (size_le_of_normal (normal_simplify f)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (leaves_simplify_le f)) _)
  · exact decide_eq_true ⟨leaves_simplify_le _, by simpa [Good] using h⟩

theorem search_total (hq : 0 < q) : ∃ s, (search q s).isSome := by
  let f := thresholdGate q (q/2 + 1)
  refine ⟨f.leaves, search_success ?_⟩
  intro x
  simp [f, eval_thresholdGate]
  omega

def gate (q : ℕ) (hq : 0 < q) : Formula (Fin q) :=
  (search q (Nat.find (search_total hq))).get (Nat.find_spec (search_total hq))

theorem gate_spec (hq : 0 < q) :
    (gate q hq).leaves ≤ Nat.find (search_total hq) ∧ Good (gate q hq) := by
  have he : (candidates (List.finRange q) (Nat.find (search_total hq))).find?
      (fun f => decide (f.leaves ≤ Nat.find (search_total hq) ∧ Good f)) = some (gate q hq) :=
    Option.get_mem (Nat.find_spec (search_total hq))
  have h := List.find?_some he
  exact of_decide_eq_true h

theorem gate_minimal (hq : 0 < q) {f : Formula (Fin q)} (hf : Good f) :
    (gate q hq).leaves ≤ f.leaves :=
  (gate_spec hq).1.trans (Nat.find_min' _ (search_success hf))

/-- For a constant gap we only pay for the last, squaring phase of amplification
as a function of q. The gate is selected by deterministic bounded search. -/
theorem gate_quadratic : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (hq : 0 < q),
    ((gate q hq).leaves : ℝ) ≤ C * q ^ 2 := by
  obtain ⟨C, hC, hamp⟩ := amplify
  refine ⟨9 * C * ((5/8 : ℝ) - 3/8) ^ (-(γ - 2)), by
    have : (0 : ℝ) < 5/8 - 3/8 := by norm_num
    positivity, ?_⟩
  intro q hq
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := by positivity
  obtain ⟨R, hs, hr⟩ := exists_orSample (S := Fin q) (by simpa)
    (fun p => Formula.var p) (fun _ => le_rfl) 1
  have hprob (x : Fin q → Bool) : R.prob x = (weight x : ℝ) / q := by
    rw [hr, weight_eq_sum_boolInd, Fintype.card_fin]
    simp
  let A := Finset.univ.filter fun x : Fin q → Bool => 5*q ≤ 8 * weight x
  let Z := Finset.univ.filter fun x : Fin q → Bool => 8 * weight x ≤ 3*q
  obtain ⟨f, ha, hz, hl⟩ := hamp R 1 (3/8) (5/8) A Z hs (by norm_num)
    (fun x hx => by
      have ht : (5 : ℝ)*q ≤ 8*weight x := by exact_mod_cast (Finset.mem_filter.mp hx).2
      rw [hprob, le_div_iff₀ hp]
      linarith)
    (fun x hx => by
      have ht : (8 : ℝ)*weight x ≤ 3*q := by exact_mod_cast (Finset.mem_filter.mp hx).2
      rw [hprob, div_le_iff₀ hp]
      linarith)
  have hf : Good f := fun x =>
    ⟨fun h => ha x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
     fun h => hz x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  have hn : ((A.card + Z.card : ℕ) : ℝ) ≤ 2 ^ (q + 1) := by
    have a : A.card ≤ 2 ^ q := (Finset.card_le_univ _).trans (by simp)
    have z : Z.card ≤ 2 ^ q := (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast (show A.card + Z.card ≤ 2 ^ (q + 1) by rw [pow_succ]; omega)
  have hlog : Real.log ((A.card + Z.card : ℕ) : ℝ) ≤ (q+1) * Real.log 2 := by
    rcases Nat.eq_zero_or_pos (A.card + Z.card) with he | he
    · rw [he, Nat.cast_zero, Real.log_zero]
      positivity
    · apply (Real.log_le_log (by exact_mod_cast he) hn).trans
      rw [Real.log_pow]
      push_cast
      exact le_rfl
  have h0 := Real.log_natCast_nonneg (A.card + Z.card)
  push_cast at h0 hlog
  have hsq : (1 + Real.log (A.card + Z.card)) ^ 2 ≤ (3 * (q : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith [Real.log_two_lt_d9]) 2
  apply (Nat.cast_le.mpr (gate_minimal hq hf) : ((gate q hq).leaves : ℝ) ≤ f.leaves).trans
  apply hl.trans
  have hpos : (0 : ℝ) < 5/8 - 3/8 := by norm_num
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by push_cast; ring)

/-- The number of bits disagreeing with the promised answer. -/
def wrong (b : Bool) (x : Fin q → Bool) := weight (fun i => x i != b)

@[simp] theorem wrong_false (x : Fin q → Bool) : wrong false x = weight x := by simp [wrong]

theorem wrong_true (x : Fin q → Bool) : weight x + wrong true x = q := by
  simpa [wrong] using weight_add_weight_not x

theorem gate_eval (hq : 0 < q) (b : Bool) (x : Fin q → Bool)
    (h : (wrong b x : ℝ) < 3/8 * q) : (gate q hq).eval x = b := by
  have ht : 8 * wrong b x ≤ 3*q := by
    exact_mod_cast (show (8 : ℝ) * wrong b x ≤ 3*q by linarith)
  cases b
  · exact ((gate_spec hq).2 x).2 (by simpa using ht)
  · exact ((gate_spec hq).2 x).1 (by have := wrong_true x; omega)

theorem exact_eval (b : Bool) (x : Fin q → Bool)
    (h : (wrong b x : ℝ) < 1/2 * q) : (thresholdGate q (q/2+1)).eval x = b := by
  have ht : 2 * wrong b x < q := by exact_mod_cast (show (2 : ℝ) * wrong b x < q by linarith)
  rw [eval_thresholdGate]
  cases b
  · rw [wrong_false] at ht
    exact decide_eq_false (by omega)
  · exact decide_eq_true (by have := wrong_true x; omega)

end ExplicitMajority.Global.Reader
