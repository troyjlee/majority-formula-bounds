import ExplicitMajority.Pool.Permanent
import ExplicitMajority.Pool.Opening

/-!
# Routing the outputs of a paired comparison

A wire is indexed by its pairing, sign, sending column and zero-based rank.
Its destination is fixed independently of the input. The two Boolean outputs
of a comparator are actual bits. A high mark is a zero.
-/

namespace ExplicitMajority.Central

open Finset Routing

variable {n p lo hi : ℕ}

abbrev Edge (n p : ℕ) := Bool → Bool → Fin n → ℕ → Fin p

def bit (high : Bool) (A F : ℤ) (q : ℕ) : Bool :=
  if high then lowBit A (q+1) || highBit F (q+1)
  else lowBit A (q+1) && highBit F (q+1)

def marks (lo hi : ℕ) (h : Bool) (A F : ℤ) :=
  (Ico lo hi).filter fun q => if h then !bit h A F q else bit h A F q

theorem marks_low (lo hi : ℕ) (A F : ℤ) :
    marks lo hi false A F = Ico (max (-F).toNat lo) (min A.toNat hi) := by
  ext q
  simp only [marks, mem_filter, mem_Ico, bit, Bool.false_eq_true, ↓reduceIte, pairing1_low_iff]
  omega

theorem marks_high (lo hi : ℕ) (A F : ℤ) :
    marks lo hi true A F = Ico (max A.toNat lo) (min (-F).toNat hi) := by
  ext q
  simp only [marks, mem_filter, mem_Ico, bit, ↓reduceIte, pairing1_high_iff]
  omega

def pile (π : Edge n p) (lo hi : ℕ) (A F : Fin n → ℤ) (h : Bool) (k : Fin p) : ℕ :=
  ∑ c, (((marks lo hi h (A c) (F c)).filter fun q => π false h c q = k).card +
    ((marks lo hi h (F c) (A c)).filter fun q => π true h c q = k).card)

theorem pile_total (π : Edge n p) (lo hi : ℕ) (A F : Fin n → ℤ) (h : Bool) :
    ∑ k, (pile π lo hi A F h k : ℝ) =
      ∑ c, (((marks lo hi h (A c) (F c)).card : ℝ) + (marks lo hi h (F c) (A c)).card) := by
  simp only [pile, Nat.cast_sum, Nat.cast_add]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise (fun q _ => mem_univ (π false h c q)),
    ← card_eq_sum_card_fiberwise (fun q _ => mem_univ (π true h c q))]

theorem interval_card (a b : ℕ) (h : lo ≤ hi) :
    ((Ico (max b lo) (min a hi)).card : ℝ) =
    ((a - max b lo : ℕ) : ℝ) - ((a - max b hi : ℕ) : ℝ) := by
  rw [Nat.card_Ico, eq_sub_iff_add_eq, ← Nat.cast_add]
  congr 1
  omega

theorem pile_mass (π : Edge n p) (A F : Fin n → ℤ) (h : lo ≤ hi) :
    (∑ k, (pile π lo hi A F false k : ℝ)) + (∑ k, (pile π lo hi A F true k : ℝ)) =
      (∑ c, (survAbove (A c) (F c) lo : ℝ)) - ∑ c, (survAbove (A c) (F c) hi : ℝ) := by
  rw [pile_total, pile_total, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [marks_low, marks_high, interval_card _ _ h, survAbove, Nat.cast_add]
  ring

theorem pile_signed (π : Edge n p) (A F : Fin n → ℤ) (h : lo ≤ hi) :
    (∑ k, (pile π lo hi A F false k : ℝ)) - (∑ k, (pile π lo hi A F true k : ℝ)) =
      (∑ c, (sSurvAbove (A c) (F c) lo : ℝ)) - ∑ c, (sSurvAbove (A c) (F c) hi : ℝ) := by
  rw [pile_total, pile_total, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [marks_low, marks_high, interval_card _ _ h, sSurvAbove, Int.cast_sub, Int.cast_add,
    Int.cast_natCast]
  ring

end ExplicitMajority.Central
