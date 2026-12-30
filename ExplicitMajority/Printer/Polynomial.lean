import ExplicitMajority.Printer.Circuit

/-!
# From polynomial-time shared circuits to polynomial-time tree printing

A fixed program cannot grow any stack by more than a fixed number of bits per step.
Consequently the generated circuit has polynomial bit length, even when its generator
comes with only a time bound. The second factor in the unfolding time is bounded by
the leaf theorem after simplifying constants. Both bounds are uniform in the rank.
-/

namespace ExplicitMajority.Printer

open Turing Polynomial

namespace Program

variable {K L S : Type} [DecidableEq K]

/-- A syntactic upper bound on the number of pushes in a single transition. -/
def pushes : BitStmt K L S → ℕ
  | .push _ _ p => pushes p + 1
  | .pop _ _ p | .peek _ _ p | .load _ p => pushes p
  | .branch _ p q => pushes p + pushes q
  | .goto _ | .halt => 0

theorem stack_step (p : BitStmt K L S) (s : S) (stk : K → List Bool) (o : K) :
    ((TM2.stepAux p s stk).stk o).length ≤ (stk o).length + pushes p := by
  induction p generalizing s stk with
  | push k f p ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : o = k <;> simp [h]
    omega
  | pop k f p ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : o = k <;> simp [h]
  | peek _ _ _ ih | load _ _ ih => apply ih
  | branch f p q hp hq =>
    simp only [TM2.stepAux, pushes]
    cases f s
    · exact (hq _ _).trans (by omega)
    · exact (hp _ _).trans (by omega)
  | goto _ | halt => exact le_rfl

def capacity (A : Program K) : ℕ := ∑ l, pushes (A.code l)

theorem stack_growth (A : Program K) (o : K) {a b : A.Cfg}
    (h : TM2.step A.code a = some b) :
    (b.stk o).length ≤ (a.stk o).length + A.capacity := by
  rcases a with ⟨_ | l, s, stk⟩
  · contradiction
  · simp only [TM2.step, Option.some.injEq] at h
    subst b
    exact (stack_step (A.code l) s stk o).trans (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun i => pushes (A.code i)) (by intros; omega)
        (Finset.mem_univ l)) _)

theorem stack_steps (A : Program K) (o : K) {a b : A.Cfg} (t : ℕ)
    (h : (flip bind (TM2.step A.code))^[t] (some a) = some b) :
    (b.stk o).length ≤ (a.stk o).length + t * A.capacity := by
  induction t generalizing a with
  | zero => simp_all
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind (TM2.step A.code))^[t] (TM2.step A.code a) = some b at h
    cases he : TM2.step A.code a with
    | none =>
      rw [he, Function.iterate_fixed (show flip bind (TM2.step A.code) none = none from rfl)] at h
      contradiction
    | some d =>
      rw [he] at h
      have := ih h
      have := A.stack_growth o he
      rw [Nat.succ_mul]
      omega

theorem Computes.length_le {A : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : A.Computes i o x y t) : y.length ≤ x.length + t * A.capacity := by
  obtain ⟨h⟩ := h
  have e := A.stack_steps o _ h.evals_in_steps
  have := Nat.mul_le_mul_right A.capacity h.steps_le_m
  by_cases hi : o = i <;> simp [start, finish, hi] at e <;> omega

end Program

/-- A uniform polynomial bound, absorbing the finitely many exceptional sizes. -/
theorem polynomial_nodes {build : Builder} {a : ℝ} (h : LeafExponent build a) :
    ∃ p : Polynomial ℕ, ∀ q : Query, (build q.1 q.2).simplify.size ≤ p.eval (encodeQuery q).length := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (a + 1)
  let total := fun n => ∑ j, (build n j).leaves
  let small := ∑ n ∈ Finset.range N, total n
  refine ⟨C 2 * (C small + X ^ k) + C 1, ?_⟩
  rintro ⟨n, j⟩
  have hl : (build n j).leaves ≤ small + n ^ k := by
    by_cases hn : N ≤ n
    · have hp : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt
        (Nat.zero_le j.val |>.trans_lt j.isLt))
      have e := (hN n hn j).trans (Real.rpow_le_rpow_of_exponent_le hp hk.le)
      rw [Real.rpow_natCast] at e
      exact (show (build n j).leaves ≤ n ^ k by exact_mod_cast e).trans (Nat.le_add_left _ _)
    · have h1 : (build n j).leaves ≤ total n :=
        Finset.single_le_sum (f := fun i => (build n i).leaves) (by intros; omega) (Finset.mem_univ j)
      have h2 : total n ≤ small :=
        Finset.single_le_sum (f := total) (by intros; omega) (Finset.mem_range.mpr (by omega))
      exact (h1.trans h2).trans (Nat.le_add_right _ _)
  simp only [eval_add, eval_mul, eval_C, eval_X_pow, length_encodeQuery]
  have e := (build n j).leaves_simplify_le
  have e' := Formula.size_le_of_normal (build n j).normal_simplify
  have hp := Nat.pow_le_pow_left (show n ≤ n + 1 + width n by omega) k
  omega

/-- A generator produces the compiled table of a simplified DAG from a query and
returns with its work stacks empty. The table and the time polynomial may depend
on the builder. The program and the polynomial are fixed across all queries. -/
def PolyCircuit (build : Builder) : Prop :=
  ∃ (c : (q : Query) → Circuit q.1) (A : Program Unfold.Stack) (i : Unfold.Stack)
    (p : Polynomial ℕ), ∀ q : Query,
      (c q).tree 0 = (build q.1 q.2).simplify ∧
      A.Computes i .tape (encodeQuery q) (c q).compile (p.eval (encodeQuery q).length)

/-- The machine for the explicit construction only needs to produce a circuit.
Tree printing, including every duplicate, follows from the leaf estimate. -/
theorem PolyCircuit.polyPrinter {build : Builder} {a : ℝ} (hc : PolyCircuit build)
    (hl : LeafExponent build a) : PolyPrinter build := by
  obtain ⟨c, A, i, p, h⟩ := hc
  obtain ⟨s, hs⟩ := polynomial_nodes hl
  let L := X + p * C A.capacity
  let time := p + (C 24 * (L + C 1) * s + L + C 2)
  apply (A.seq Unfold.machine).polyPrinter_of_computes i .result build time
  intro q
  obtain ⟨hq, ha⟩ := h q
  have hb := (c q).computes
  rw [hq] at hb
  have hL : (c q).compile.length ≤ L.eval (encodeQuery q).length := by
    simp only [L, eval_add, eval_X, eval_mul, eval_C]
    exact ha.length_le
  have hab := Program.seq_computes A Unfold.machine ha hb
  apply Runs.mono hab
  simp only [time, eval_add, eval_mul, eval_C]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hL _)) (hs q)) hL) _) _

end ExplicitMajority.Printer
