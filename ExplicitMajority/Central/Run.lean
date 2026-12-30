import ExplicitMajority.Central.Edge

/-!
# A deterministic two-step recurrence on the rounded layout

The main comparison takes a prefix from the preceding pass and the waiting
strip from the pass before that. Only the immediate edge supplies the companion.
Pass zero is empty. Pass one is the pooled column on each baseline.
-/

namespace ExplicitMajority.Central

open Routing Schedule.Exact

variable {l r t n : ℕ}

structure Sheet (n : ℕ) where
  main : Bool → Fin n → ℕ
  aux : Bool → Fin n → ℕ

def Sheet.A (S : Sheet n) (L : ℕ) (c : Fin n) := clipSigned (S.main false c) (S.main true c) L
def Sheet.F (S : Sheet n) (K : ℕ) (c : Fin n) := clipSigned (S.aux false c) (S.aux true c) K

structure Routes (l r : ℕ) where
  now (i : ℕ) : Edge (columns l r i) (columns l r (i+1))
  later (i : ℕ) : Edge (columns l r i) (columns l r (i+2))

def seed (l : ℕ) (x y : Fin r → ℕ) : Sheet (columns l r 1) where
  main h k := if h then y (Pool.firstCol l r k) else x (Pool.firstCol l r k)
  aux _ _ := 0

def advance (K : ℕ) (R : Routes l r) (i : ℕ) (P : Sheet (columns l r i))
    (Q : Sheet (columns l r (i+1))) : Sheet (columns l r (i+2)) where
  main h k :=
    pile (R.now (i+1)) 0 (mainCut l (i+1)) (Q.A (common K l (i+1)))
      (Q.F (companion K l (i+1))) h k +
    pile (R.later i) (forward l i) (returnCut l i) (P.A (common K l i))
      (P.F (companion K l i)) h k
  aux := pile (R.now (i+1)) (mainCut l (i+1)) (forward l (i+1))
    (Q.A (common K l (i+1))) (Q.F (companion K l (i+1)))

def run (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ) : (i : ℕ) → Sheet (columns l r i)
  | 0 => ⟨fun _ _ => 0, fun _ _ => 0⟩
  | 1 => seed l x y
  | i+2 => advance K R i (run K R x y i) (run K R x y (i+1))

def trace (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ) : Passes :=
  layout K l r (fun i => (run K R x y i).main false) (fun i => (run K R x y i).main true)
    (fun i => (run K R x y i).aux false) (fun i => (run K R x y i).aux true)

open Pool Round

theorem trace_eq (K : ℕ) (R : Routes l r) (G : Graphs) (P Q : Inputs l r t) :
    let S := run K R (P.total G) (Q.total G)
    trace K R (P.total G) (Q.total G) = passes K G P Q
      (fun i => (S i).main false) (fun i => (S i).main true)
      (fun i => (S i).aux false) (fun i => (S i).aux true) := by
  dsimp only [trace, passes]
  congr 1 <;> funext i <;> by_cases hi : i = 1
  all_goals first
    | subst i; rw [feed_one, run]; rfl
    | rw [feed, dite_eq_right hi]

end ExplicitMajority.Central
