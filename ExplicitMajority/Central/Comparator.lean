import ExplicitMajority.Central.Run

/-!
# Executable paired comparisons on raw formula lists

A sign is padded with its unmarked bit. The high rank at zero-based
position q tests the signed threshold −q. Beyond a cap its value is
constant. Both pairings use only monotone gates on the actual bits.
-/

namespace ExplicitMajority.Central

open Formula Routing Pool

variable {α : Type} {n : ℕ}

abbrev Lists (α : Type) (n : ℕ) := Bool → Bool → Fin n → List (Formula α)

def count (x : α → Bool) (h : Bool) := value (unitMark (flag h x))

def read (x : α → Bool) (B : Lists α n) : Sheet n where
  main h k := count x h (B false h k)
  aux h k := count x h (B true h k)

def padded (a b : List (Formula α)) (N : ℕ) : Fin N ⊕ Fin N → Formula α :=
  Sum.elim (sample a (.const false)) (sample b (.const true))

def rank (c : α → ℕ) (a b : List (Formula α)) (L : ℕ) (h : Bool) (q : ℕ) : Formula α :=
  let N := max a.length b.length
  let σ := padded a b N
  let t : ℤ := if h then -(q:ℤ) else (q:ℤ)+1
  if q < L then (signedRankFor N L t (fun k => (σ k).charge c)).subst σ
  else .const h

theorem padded_count (x : α → Bool) (a : List (Formula α)) (h : Bool) {N : ℕ}
    (ha : a.length ≤ N) :
    weight (fun i : Fin N => flag h x (sample a (.const h) i)) = count x h a := by
  rw [weight_sum, sample_sum _ _ _ _ ha]
  · rfl
  · simp [unitMark, flag_pad]

theorem rank_eval (c : α → ℕ) (a b : List (Formula α)) (L : ℕ) (h : Bool) (q : ℕ)
    (x : α → Bool) :
    let z := clipSigned (count x false a) (count x true b) L
    (rank c a b L h q).eval x = if h then highBit z (q+1) else lowBit z (q+1) := by
  intro z
  dsimp only [rank]
  split
  · rw [eval_subst, eval_signedRankFor]
    have he : z = clipSigned (weight (fun i : Fin (max a.length b.length) =>
        flag false x (sample a (.const false) i))) (weight (fun i : Fin (max a.length b.length) =>
        flag true x (sample b (.const true) i))) L := by
      rw [padded_count _ _ _ (le_max_left _ _), padded_count _ _ _ (le_max_right _ _)]
    rw [he]
    cases h <;> simp only [highBit_eq, lowBit, ↓reduceIte, Bool.false_eq_true,
      clipSigned, Nat.cast_min, Nat.cast_add, Nat.cast_one, show ∀ q : ℤ, 1-(q+1) = -q by
        intro j; ring] <;> rfl
  · have hz : z.natAbs ≤ L := natAbs_clipSigned_le _ _ _
    cases h <;> symm <;> simp only [eval, highBit, lowBit, ↓reduceIte, Bool.false_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not] <;>
      omega

def wire (c : α → ℕ) (B : Lists α n) (L K : ℕ) (swap h : Bool) (k : Fin n) (q : ℕ) :=
  let a := rank c (B swap false k) (B swap true k) (if swap then K else L) false q
  let b := rank c (B (!swap) false k) (B (!swap) true k) (if swap then L else K) true q
  if h then Formula.or a b else Formula.and a b

theorem wire_eval (c : α → ℕ) (B : Lists α n) (L K : ℕ) (swap h : Bool) (k : Fin n)
    (q : ℕ) (x : α → Bool) :
    let A := (read x B).A L k
    let F := (read x B).F K k
    (wire c B L K swap h k q).eval x = if swap then bit h F A q else bit h A F q := by
  cases swap <;> cases h <;> simp only [wire, eval, rank_eval, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] <;> rfl

end ExplicitMajority.Central
