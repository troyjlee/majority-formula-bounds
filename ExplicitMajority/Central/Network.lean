import ExplicitMajority.Central.Delivery

/-!
# The central formula network

Raw lists are built without an assignment. Evaluating all the lists commutes
with the numerical recurrence for any destination functions.
-/

namespace ExplicitMajority.Central

open Pool Round Schedule.Exact

variable {α : Type} {l r t : ℕ} (c : α → ℕ) (K : ℕ) (R : Routes l r)

def join (i : ℕ) (P : Lists α (columns l r i)) (Q : Lists α (columns l r (i+1))) :
    Lists α (columns l r (i+2)) :=
  fun aux h k =>
    let f := deliver c Q (common K l (i+1)) (companion K l (i+1)) (R.now (i+1))
    if aux then f (mainCut l (i+1)) (forward l (i+1)) h k
    else f 0 (mainCut l (i+1)) h k ++
      deliver c P (common K l i) (companion K l i) (R.later i) (forward l i) (returnCut l i) h k

theorem read_join (i : ℕ) (P : Lists α (columns l r i)) (Q : Lists α (columns l r (i+1)))
    (x : α → Bool) :
    read x (join c K R i P Q) = advance K R i (read x P) (read x Q) := by
  simp only [read, join, Bool.false_eq_true, ↓reduceIte, count_append, deliver_count, advance]

def first (G : Graphs) (W V : Columns l r t α) : Lists α (columns l r 1) :=
  fun aux h k => if aux then [] else
    (if h then V else W).column G (.const h) (firstCol l r k)

theorem first_read (G : Graphs) (W V : Columns l r t α) (x : α → Bool)
    (hw : W.Sorted (flag false x)) (hv : V.Sorted (flag true x)) :
    read x (first G W V) =
      seed l ((W.inputs (flag false x)).total G) ((V.inputs (flag true x)).total G) := by
  unfold read seed
  congr 1
  · funext h k
    cases h
    · exact W.column_count G (flag_pad false x) hw _
    · exact V.column_count G (flag_pad true x) hv _

def network (B : Lists α (columns l r 1)) : (i : ℕ) → Lists α (columns l r i)
  | 0 => fun _ _ _ => []
  | 1 => B
  | i+2 => join c K R i (network B i) (network B (i+1))

theorem network_read (B : Lists α (columns l r 1)) (x : α → Bool) {u w : Fin r → ℕ}
    (hb : read x B = seed l u w) (i : ℕ) :
    read x (network c K R B i) = run K R u w i := by
  induction i using Nat.twoStepInduction with
  | zero => rw [network, run]; rfl
  | one => rw [network, run, hb]
  | more i hi hj => rw [network, run, read_join, hi, hj]

theorem pooled_network (G : Graphs) (W V : Columns l r t α) (x : α → Bool)
    (hw : W.Sorted (flag false x)) (hv : V.Sorted (flag true x)) (i : ℕ) :
    read x (network c K R (first G W V) i) =
      run K R ((W.inputs (flag false x)).total G) ((V.inputs (flag true x)).total G) i :=
  network_read c K R _ x (first_read G W V x hw hv) i

end ExplicitMajority.Central
