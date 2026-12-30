import ExplicitMajority.Central.Comparator

/-!
# Delivering actual wires to the next columns

The lists are enumerated by sending column, pairing and rank. The
destination filters include every wire exactly once, also for costs.
-/

namespace ExplicitMajority.Central

open Finset Routing Pool

variable {α : Type} {n p : ℕ}

def listOn (s : Finset ℕ) (f : ℕ → α) := (s.sort (· ≤ ·)).map f

theorem value_listOn (g : α → ℕ) (s : Finset ℕ) (f : ℕ → α) :
    value g (listOn s f) = ∑ q ∈ s, g (f q) := by
  rw [value, listOn, List.map_map, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  rfl

theorem count_append (x : α → Bool) (h : Bool) (a b : List (Formula α)) :
    count x h (a ++ b) = count x h a + count x h b := by simp [count, value]

theorem count_listOn (x : α → Bool) (h : Bool) (s : Finset ℕ) (f : ℕ → Formula α) :
    count x h (listOn s f) = (s.filter fun q => flag h x (f q)).card := by
  rw [count, value_listOn, card_filter]
  rfl

variable (c : α → ℕ) (B : Lists α n) (L K : ℕ)

def deliver (π : Edge n p) (lo hi : ℕ) (h : Bool) (k : Fin p) :=
  collect fun j =>
    listOn ((Ico lo hi).filter fun q => π false h j q = k) (wire c B L K false h j) ++
    listOn ((Ico lo hi).filter fun q => π true h j q = k) (wire c B L K true h j)

theorem deliver_count (π : Edge n p) (lo hi : ℕ) (h : Bool) (k : Fin p) (x : α → Bool) :
    count x h (deliver c B L K π lo hi h k) =
      pile π lo hi ((read x B).A L) ((read x B).F K) h k := by
  rw [count, deliver, value_collect, pile]
  refine sum_congr rfl fun j _ => ?_
  rw [← count, count_append, count_listOn, count_listOn]
  simp only [marks, filter_filter, flag, wire_eval, Bool.false_eq_true, ↓reduceIte, and_comm]

theorem value_append (f : α → ℕ) (a b : List α) :
    value f (a ++ b) = value f a + value f b := by simp [value]

theorem deliver_value (π : Edge n p) (lo hi : ℕ) (h : Bool) (f : Formula α → ℕ) :
    ∑ k, value f (deliver c B L K π lo hi h k) =
      ∑ j, ∑ q ∈ Ico lo hi, (f (wire c B L K false h j q) + f (wire c B L K true h j q)) := by
  simp only [deliver, value_collect, value_append, value_listOn]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_add_distrib, sum_add_distrib,
      ← sum_fiberwise_of_maps_to (fun q _ => mem_univ (π false h j q))
        (fun q => f (wire c B L K false h j q)),
      ← sum_fiberwise_of_maps_to (fun q _ => mem_univ (π true h j q))
        (fun q => f (wire c B L K true h j q))]

end ExplicitMajority.Central
