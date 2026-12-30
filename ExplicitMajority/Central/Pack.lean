import ExplicitMajority.Central.Interleave
import ExplicitMajority.Central.Verified

/-!
# Copying a reorganized collection of permanent and side outputs

The same multiplicity applies to all signs and levels. A reorganization
may change the lists, provided it keeps each sign's total mark count.
The layout needs a length bound on each sign, including internal padding.
-/

namespace ExplicitMajority.Central

open Finset Global Pool Round Schedule.Exact

variable {α : Type} {l r t : ℕ}

def duplicate (n : ℕ) (xs : List α) := xs.flatMap (List.replicate n)

theorem duplicate_length (n : ℕ) (xs : List α) :
    (duplicate n xs).length = n*xs.length := by
  induction xs with
  | nil => simp [duplicate]
  | cons a xs ih =>
    rw [duplicate, List.flatMap_cons, List.length_append, List.length_replicate, ← duplicate,
      ih, List.length_cons, Nat.mul_succ, add_comm]

theorem duplicate_value (n : ℕ) (xs : List α) (f : α → ℕ) :
    value f (duplicate n xs) = n * value f xs := by
  induction xs with
  | nil => simp [value, duplicate]
  | cons a xs ih =>
    rw [duplicate, List.flatMap_cons, value_append, ← duplicate, ih]
    simp [value, Nat.mul_add]

def mult (l : ℕ) := 2^l*copies l

def pack (l r t : ℕ) (B : Bool → List (Formula α)) :=
  interleave l (copies l*r) t (fun h => duplicate (mult l) (B h))

def Room (l r t : ℕ) (B : Bool → List (Formula α)) :=
  ∀ h, mult l * (B h).length ≤ capacity l (copies l*r) t

theorem pack_signed {B : Bool → List (Formula α)} (hb : Room l r t B) (x : α → Bool) :
    signedDiff (high l (copies l*r) (t+1)) (fun i => (pack l r t B i).eval x) =
      (mult l:ℤ) * ((count x false (B false):ℤ) - count x true (B true)) := by
  rw [pack, interleave_signed _ (fun h => by rw [duplicate_length]; exact hb h), count, count,
    duplicate_value, duplicate_value, Nat.cast_mul, Nat.cast_mul, mul_sub]

theorem pack_cost {B : Bool → List (Formula α)} (hb : Room l r t B) (c : α → ℕ) :
    (∑ i, (pack l r t B i).charge c) =
      mult l * (value (Formula.charge c) (B true) + value (Formula.charge c) (B false)) := by
  rw [pack, interleave_cost _ (fun h => by rw [duplicate_length]; exact hb h),
    duplicate_value, duplicate_value, Nat.mul_add]

/-- Exactly the signed equation in the round invariant. The premises
about reorganization are unsigned counts, one for each sign. -/
theorem round_signed (j : ℕ) (G : Graphs) (R : Routes l r)
    (W V : Columns l r t (Fin (size l r t))) (c : Fin (size l r t) → ℕ)
    (z : Fin (size l r t) → Bool) (hw : W.Sorted (flag false z)) (hv : V.Sorted (flag true z))
    {q : ℕ} (hp : (W.inputs (flag false z)).Valid q false z)
    (hq : (V.inputs (flag true z)).Valid q true z)
    {B : Bool → List (Formula (Fin (size l r t)))} (hb : Room l r t B)
    (hm : ∀ h, count z h (B h) =
      count z h (builder j G R W V c h) + beyond h z (used l t)) :
    signedDiff (high l (copies l*r) (t+1)) (fun i => (pack l r t B i).eval z) =
      (mult l:ℤ) * signedDiff (high l r t) z := by
  rw [pack_signed hb, hm, hm, Nat.cast_add, Nat.cast_add, add_sub_add_comm]
  exact congrArg ((mult l:ℤ) * ·) (finish_signed c (j+13) (early G R) G W V z hw hv hp hq)

end ExplicitMajority.Central
