import ExplicitMajority.Formula.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Threshold functions and the target interface

`weight x` is the number of true inputs. A `Builder` prints a formula on the inputs `Fin n` for
every `j : Fin n`, meant for the threshold `j + 1`. So exactly the thresholds `1, …, n` are
requested, and `n = 0` requests nothing. `Correct build` says every printed formula computes its
threshold on every input. `LeafExponent build a` says that for every `ε > 0`, all printed
formulas on `n ≥ N(ε)` inputs have at most `n ^ (a + ε)` variable leaves. These are the
interfaces of the plan's final theorem `∃ build, Correct build ∧ LeafExponent build α ∧
PolyPrinter build`. See `Printer/Encoding.lean` for `PolyPrinter` and `Global/Exponent.lean` for
`alpha`. The conditional assembly theorem is in `Printer/Generator.lean`.

`atLeast n k` is the recursion `T(n+1, k+1) = (xₙ ∧ T(n, k)) ∨ T(n, k+1)` on the last input. It is
exact and has fewer than `2 ^ n` leaves, so `naiveBuilder` is a correct builder of exponential
size. It shows that `Correct` can be met, and it is the construction for bounded input lengths.
-/

namespace ExplicitMajority

open Formula

/-- The number of true inputs. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

theorem weight_castSucc {n : ℕ} (x : Fin (n + 1) → Bool) :
    weight x = weight (fun i : Fin n => x i.castSucc) + if x (Fin.last n) = true then 1 else 0 := by
  simp only [weight, Finset.card_filter]
  exact Fin.sum_univ_castSucc _

/-- A builder prints a formula on the inputs `Fin n` for every `j : Fin n` (threshold `j + 1`). -/
abbrev Builder := (n : ℕ) → Fin n → Formula (Fin n)

/-- Every printed formula computes its threshold: `build n j` accepts exactly the inputs with at
least `j + 1` true bits. -/
def Correct (build : Builder) : Prop :=
  ∀ (n : ℕ) (j : Fin n) (x : Fin n → Bool), (build n j).eval x = decide (j.val + 1 ≤ weight x)

/-- The printed formulas have `n ^ (a + o(1))` variable leaves, uniformly in the threshold. -/
def LeafExponent (build : Builder) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j : Fin n,
    ((build n j).leaves : ℝ) ≤ (n : ℝ) ^ (a + ε)

/-- "At least `k` of the inputs `Fin n` are true", by recursion on the last input. -/
def atLeast : (n : ℕ) → ℕ → Formula (Fin n)
  | _, 0 => .const true
  | 0, _ + 1 => .const false
  | n + 1, k + 1 =>
    .or (.and (.var (Fin.last n)) ((atLeast n k).rename Fin.castSucc))
      ((atLeast n (k + 1)).rename Fin.castSucc)

theorem eval_atLeast :
    ∀ (n k : ℕ) (x : Fin n → Bool), (atLeast n k).eval x = decide (k ≤ weight x)
  | n, 0, x => by simp [atLeast]
  | 0, k + 1, x => by simp [atLeast, weight]
  | n + 1, k + 1, x => by
    rw [weight_castSucc]
    simp only [atLeast, eval, eval_rename, eval_atLeast n k, eval_atLeast n (k + 1)]
    cases x (Fin.last n) <;> simp
    omega

theorem leaves_atLeast_lt : ∀ n k : ℕ, (atLeast n k).leaves < 2 ^ n
  | n, 0 => by simp only [atLeast, leaves]; positivity
  | 0, k + 1 => by simp only [atLeast, leaves]; positivity
  | n + 1, k + 1 => by
    have h₁ := leaves_atLeast_lt n k
    have h₂ := leaves_atLeast_lt n (k + 1)
    simp only [atLeast, leaves, leaves_rename]
    rw [pow_succ]
    omega

/-- The exact builder of exponential size: `n, j ↦ atLeast n (j + 1)`. -/
def naiveBuilder : Builder := fun n j => atLeast n (j.val + 1)

theorem naiveBuilder_correct : Correct naiveBuilder :=
  fun n j x => eval_atLeast n (j.val + 1) x

theorem naiveBuilder_leaves_lt (n : ℕ) (j : Fin n) : (naiveBuilder n j).leaves < 2 ^ n :=
  leaves_atLeast_lt n (j.val + 1)

end ExplicitMajority
