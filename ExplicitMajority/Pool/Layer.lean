import ExplicitMajority.Pool.Inputs

/-!
# Compiling a collection of lists to raw columns

Each column is an executable list of slot labels. No label depends on
the Boolean input. A padding label carries zero price and zero marks.
-/

namespace ExplicitMajority.Pool

open Finset Routing

variable {n r : ℕ} {α M : Type} [AddCommMonoid M]

def collect (x : Fin n → List α) := (List.ofFn x).flatten

def value (f : α → M) (xs : List α) := (xs.map f).sum

theorem value_ofFn (f : α → M) (x : Fin n → α) :
    value f (List.ofFn x) = ∑ i, f (x i) := by
  rw [value, List.map_ofFn, List.sum_ofFn]
  rfl

theorem value_collect (f : α → M) (x : Fin n → List α) :
    value f (collect x) = ∑ i, value f (x i) := by
  have he (L : List (List α)) : value f L.flatten = (L.map (value f)).sum := by
    induction L with
    | nil => simp [value]
    | cons a L ih =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
      simp [value]
  rw [collect, he, List.map_ofFn, List.sum_ofFn]
  rfl

theorem length_collect (x : Fin n → List α) :
    (collect x).length = ∑ i, (x i).length := by
  simp [collect, List.length_flatten, List.sum_ofFn, Function.comp_def]

def unitMark (mark : α → Bool) (x : α) : ℕ := if mark x then 1 else 0

theorem weight_sum (mark : α → Bool) (x : Fin n → α) :
    weight (fun i => mark (x i)) = ∑ i, unitMark mark (x i) := by
  rw [weight, card_filter]
  rfl

structure Layer (α : Type) (r : ℕ) where
  types : ℕ
  shape : Fin types → Shape r
  read : (i : Fin types) → Fin (shape i).g → Fin (shape i).k → Fin (shape i).h → α

namespace Layer

variable (L : Layer α r)

def lengths (mark : α → Bool) (i : Fin L.types) (b : Fin (L.shape i).g)
    (j : Fin (L.shape i).k) :=
  weight (fun t => mark (L.read i b j t))

def batch (mark : α → Bool) : Batch r where
  types := L.types
  data i := ⟨L.shape i, L.lengths mark i, fun _ _ => weight_le _⟩

def Sorted (mark : α → Bool) : Prop :=
  ∀ i b, (L.shape i).Ordered mark (L.read i b) (L.lengths mark i b)

def column (π : ℕ → Equiv.Perm (Fin r)) (pad : α) (j : Fin r) : List α :=
  collect fun i => collect fun b => List.ofFn ((L.shape i).shuffle π pad (L.read i b) j)

def cost (f : α → M) := ∑ i, ∑ b, ∑ j, ∑ t, f (L.read i b j t)

theorem column_length (π : ℕ → Equiv.Perm (Fin r)) (pad : α) (mark : α → Bool) (j : Fin r) :
    (L.column π pad j).length = height (L.batch mark).data := by
  simp [column, length_collect, height, batch, Shape.height]
  rfl

theorem marks_eq (mark : α → Bool) :
    marks (L.batch mark).data = L.cost (unitMark mark) := by
  simp only [marks, batch, Profile.marks, lengths, cost, weight_sum]
  rfl

theorem column_count (π : ℕ → Equiv.Perm (Fin r)) {pad : α} {mark : α → Bool}
    (hp : mark pad = false) (ho : L.Sorted mark) (j : Fin r) :
    value (unitMark mark) (L.column π pad j) = count (L.batch mark).data π j := by
  simp only [column, value_collect, value_ofFn, count, batch, Profile.count]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  exact (weight_sum mark _).symm.trans ((L.shape i).count_eval π hp (ho i b) j)

theorem column_cost (π : ℕ → Equiv.Perm (Fin r)) (pad : α) (f : α → M) (hp : f pad = 0) :
    (∑ j, value f (L.column π pad j)) = L.cost f := by
  simp only [column, value_collect, value_ofFn, cost]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (L.shape i).shuffle_sum π pad _ f hp

end Layer
end ExplicitMajority.Pool
