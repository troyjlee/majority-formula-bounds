import ExplicitMajority.Round.State

/-!
# Per-level budgets imply the tail bound for each sign
-/

namespace ExplicitMajority.Round

open Global Global.Scale Side Finset

variable {l r t : ℕ}

def marked (b : Bool) (y : Fin (size l r t) → Bool) (w : Fin (size l r t)) : Bool :=
  high l r t w == b && y w != b

def marks (b : Bool) (y : Fin (size l r t) → Bool) (i : ℕ) :=
  (univ.filter fun w => slots l r i ≤ w.val ∧ w.val < slots l r (i+1) ∧ marked b y w).card

def beyond (b : Bool) (y : Fin (size l r t) → Bool) (i : ℕ) :=
  (univ.filter fun w => slots l r i ≤ w.val ∧ marked b y w).card

/-- Index i starts at zero for the physical level i+1. -/
def SideBounds (y : Fin (size l r t) → Bool) : Prop :=
  ∀ b i, i < levels l t → marks b y i * (U l * H l^(i+1)) ≤ r*A l

theorem beyond_step (b : Bool) (y : Fin (size l r t) → Bool) (i : ℕ) :
    beyond b y i = marks b y i + beyond b y (i+1) := by
  rw [beyond, marks, beyond, card_filter, card_filter, card_filter, ← sum_add_distrib]
  have h : slots l r i ≤ slots l r (i+1) := slots_mono l r (Nat.le_succ i)
  apply sum_congr rfl
  intro w _
  cases hm : marked b y w <;> simp
  split_ifs <;> omega

theorem beyond_last (b : Bool) (y : Fin (size l r t) → Bool) :
    beyond b y (levels l t) = 0 := by
  rw [beyond, card_eq_zero, filter_eq_empty_iff]
  intro w _
  have := w.isLt.trans_eq (size_eq l r t)
  exact fun h => this.not_ge h.1

theorem beyond_sum (b : Bool) (y : Fin (size l r t) → Bool) (i k : ℕ) :
    beyond b y i = (∑ j ∈ range k, marks b y (i+j)) + beyond b y (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, beyond_step b y (i+k), sum_range_succ, add_assoc (∑ j ∈ range k, marks b y (i+j))]
    rfl

theorem tail (b : Bool) (y : Fin (size l r t) → Bool) (h : SideBounds y) (z : ℕ) :
    TailBudget l r z (beyond b y (min (levels l t) z)) := by
  by_cases hz : levels l t ≤ z
  · rw [min_eq_left hz, beyond_last]
    exact ⟨0, fun _ => 0, by simp, by simp⟩
  rw [min_eq_right (by omega)]
  refine ⟨levels l t - z, fun j => marks b y (z+j), ?_, fun j hj => h _ _ (by omega)⟩
  simpa only [Nat.add_sub_of_le (show z ≤ levels l t by omega), beyond_last, add_zero]
    using beyond_sum b y z (levels l t-z)

theorem tail_low (y : Fin (size l r t) → Bool) (h : SideBounds y) :
    TailBudget l r (2*depth l) (omittedLowOnes (keep l r t) (high l r t) y) := by
  convert tail false y h (2*depth l) using 1
  unfold omittedLowOnes beyond
  congr 1
  apply Finset.ext
  intro w
  rw [mem_filter, mem_filter]
  simp [keep,marked]

theorem tail_high (y : Fin (size l r t) → Bool) (h : SideBounds y) :
    TailBudget l r (2*depth l) (omittedHighZeros (keep l r t) (high l r t) y) := by
  convert tail true y h (2*depth l) using 1
  unfold omittedHighZeros beyond
  congr 1

end ExplicitMajority.Round
