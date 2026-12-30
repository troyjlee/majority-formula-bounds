import ExplicitMajority.Central.Comparator

/-!
# Packing a pair of lists into the next round

The layout uses even positions for the high side and odd positions for
the low side. Padding has no marks and no price. The lists may already
contain internal padding for the boundaries between levels.
-/

namespace ExplicitMajority.Central

open Finset Formula Round Pool Global

variable {α : Type} {n l r t : ℕ}

def capacity (l r t : ℕ) := size l r (t+1) / 2

def positions (l r t : ℕ) : Fin (capacity l r t) × Fin 2 ≃ Fin (size l r (t+1)) :=
  finProdFinEquiv.trans (finCongr (by
    rw [capacity, Round.size, Side.slots, mul_assoc]
    omega))

theorem high_position (j : Fin (capacity l r t)) (e : Fin 2) :
    high l r (t+1) (positions l r t (j,e)) = decide (e.val = 0) := by
  change decide ((e.val + 2*j.val)%2 = 0) = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt]

def pick (B : Bool → List (Formula α)) (j : Fin n) (e : Fin 2) :=
  let b := decide (e.val = 0)
  sample (B b) (.const b) j

def interleave (l r t : ℕ) (B : Bool → List (Formula α)) (i : Fin (size l r (t+1))) :=
  let p := (positions l r t).symm i
  pick B p.1 p.2

theorem at_position (B : Bool → List (Formula α)) (j : Fin (capacity l r t)) (e : Fin 2) :
    interleave l r t B (positions l r t (j,e)) = pick B j e := by
  simp [interleave]

theorem packed_count (B : Bool → List (Formula α)) (hb : ∀ h, (B h).length ≤ capacity l r t)
    (x : α → Bool) (h : Bool) :
    let y := fun i => (interleave l r t B i).eval x
    (if h then highZeros (high l r (t+1)) y else lowOnes (high l r (t+1)) y) =
      count x h (B h) := by
  have hp : unitMark (flag h x) (.const h) = 0 := by simp [unitMark, flag_pad]
  rw [count, ← sample_sum _ _ _ hp (hb h)]
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte, highZeros, lowOnes, card_filter] <;>
    rw [← (positions l r t).sum_comp, Fintype.sum_prod_type] <;> refine sum_congr rfl fun j _ => ?_
  all_goals
    rw [Fin.sum_univ_two]
    simp [at_position, high_position, pick, unitMark, flag]

theorem interleave_signed (B : Bool → List (Formula α)) (hb : ∀ h, (B h).length ≤ capacity l r t)
    (x : α → Bool) :
    signedDiff (high l r (t+1)) (fun i => (interleave l r t B i).eval x) =
      (count x false (B false):ℤ) - count x true (B true) := by
  rw [signedDiff, ← packed_count B hb x false, ← packed_count B hb x true]
  rfl

theorem interleave_cost (B : Bool → List (Formula α)) (hb : ∀ h, (B h).length ≤ capacity l r t)
    (c : α → ℕ) :
    ∑ i, (interleave l r t B i).charge c =
      value (Formula.charge c) (B true) + value (Formula.charge c) (B false) := by
  rw [← (positions l r t).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, at_position, pick, sum_add_distrib]
  exact congrArg₂ (· + ·) (sample_sum _ _ _ rfl (hb true)) (sample_sum _ _ _ rfl (hb false))

end ExplicitMajority.Central
