import ExplicitMajority.Printer.Unfold

/-!
# A polynomial-size code for circuits with sharing

A gate refers to two indices in the remainder of a topologically ordered table. These
indices are allowed to coincide. A permanent false sentinel makes lookup total.
The machine executes a circuit in time linear in its bit length times the size of its
unfolding. Every occurrence, including both copies of a repeated argument, is charged.
-/

namespace ExplicitMajority.Printer

open Unfold

inductive Node (n : ℕ)
  | input (i : Fin n)
  | value (b : Bool)
  | gate (disj : Bool) (left right : ℕ)

abbrev Circuit (n : ℕ) := List (Node n)

namespace Circuit

variable {n : ℕ}

def join (disj : Bool) (l r : Formula (Fin n)) : Formula (Fin n) :=
  if disj then .or l r else .and l r

def tree : Circuit n → ℕ → Formula (Fin n)
  | [], _ => .const false
  | _ :: c, i + 1 => tree c i
  | .input i :: _, 0 => .var i
  | .value b :: _, 0 => .const b
  | .gate d i j :: c, 0 => join d (tree c i) (tree c j)

/-- Number of instructions in a row, including the terminating return. -/
def count : Node n → ℕ
  | .input _ => width n + 3
  | .value _ => 4
  | .gate _ _ _ => 5

def offset : Circuit n → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: c, i+1 => count a + offset c i

/-- Emit right, then left, then the tag, since the result is a stack. -/
def row (c : Circuit n) : Node n → List Bool
  | .input i => literal (encodeTree (.var i))
  | .value b => literal (encodeTree (n := n) (.const b))
  | .gate d i j =>
    jump (offset c j + 4) ++ (jump (offset c i + 3) ++ literal [true, d])

def compile : Circuit n → List Bool
  | [] => literal (encodeTree (n := n) (.const false))
  | a :: c => row c a ++ compile c

theorem span_literal (w : List Bool) : Span (w.length + 1) (literal w) := by
  induction w using List.reverseRecOn with
  | nil => exact .ret .nil
  | append_singleton w b ih =>
    have e : literal (w ++ [b]) = false :: b :: literal w := by simp [literal]
    rw [e, List.length_append]
    exact .emit b ih

theorem span_row (c : Circuit n) (a : Node n) : Span (count a) (row c a) := by
  cases a with
  | input i => simpa [count, row, encodeTree] using span_literal (encodeTree (.var i))
  | value b => exact span_literal (encodeTree (n := n) (.const b))
  | gate d i j => exact .addr _ (.addr _ (span_literal [true, d]))

theorem locate (c : Circuit n) (i : ℕ) :
    ∃ p, compile c = p ++ compile (c.drop i) ∧ Span (offset c i) p := by
  induction c generalizing i with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons a c ih =>
    cases i with
    | zero => exact ⟨[], rfl, .nil⟩
    | succ i =>
      obtain ⟨p, hp, hs⟩ := ih i
      refine ⟨row c a ++ p, ?_, (span_row c a).append hs⟩
      rw [compile, List.drop_succ_cons, hp, List.append_assoc]

theorem offset_le (c : Circuit n) (i : ℕ) : offset c i ≤ c.length * (width n + 5) := by
  induction c generalizing i with
  | nil => simp [offset]
  | cons a c ih =>
    cases i with
    | zero => simp [offset]
    | succ i =>
      have h : count a ≤ width n + 5 := by cases a <;> simp [count]
      rw [offset, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add h (ih i)).trans_eq (Nat.add_comm _ _)

theorem length_row (c : Circuit n) (a : Node n) :
    (row c a).length ≤ 2 * (c.length + 1) * (width n + 5) + 20 := by
  cases a with
  | input i =>
    simp only [row, length_literal, encodeTree, List.length_cons, length_bits]
    rw [mul_assoc 2 (c.length + 1), add_mul]
    omega
  | value b => simp only [row, length_literal, encodeTree, List.length_cons, List.length_nil]; omega
  | gate d i j =>
    simp only [row, List.length_append, length_jump, length_literal, List.length_cons, List.length_nil]
    have hi := offset_le c i
    have hj := offset_le c j
    rw [mul_assoc 2 (c.length + 1), add_mul]
    omega

theorem length_compile (c : Circuit n) :
    (compile c).length ≤ c.length * (2 * c.length * (width n + 5) + 20) + 8 := by
  induction c with
  | nil => simp [compile, encodeTree]
  | cons a c ih =>
    rw [compile, List.length_append, List.length_cons, Nat.succ_mul c.length]
    have h : 2 * c.length * (width n + 5) + 20 ≤ 2 * (c.length + 1) * (width n + 5) + 20 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))) _
    have h' := Nat.mul_le_mul_left c.length h
    have hrow := length_row c a
    omega

private theorem call_at {c : Circuit n} {i : ℕ} {pre u w : List Bool} {k t s : ℕ}
    (hp : Span k pre) (child : Visit (compile (c.drop i)) w t)
    (tail : Visit (pre ++ compile c) u s) :
    Visit (jump (offset c i + k) ++ (pre ++ compile c)) (u ++ w)
      (4 * (pre ++ compile c).length + 7 + t + s) := by
  obtain ⟨p, he, hs⟩ := locate c i
  rw [he, ← List.append_assoc pre, Nat.add_comm (offset c i)]
  rw [he, ← List.append_assoc] at tail
  apply (call (hp.append hs) child tail).mono
  simp only [List.length_append]
  omega

private theorem literal_time (w x : List Bool) :
    Visit (literal w ++ x) w (24 * ((literal w ++ x).length + 1)) :=
  (visit_literal w x).mono (by simp; omega)

private theorem gate_time (c : Circuit n) (d : Bool) (i j : ℕ)
    (left : Visit (compile (c.drop i)) (encodeTree (tree c i))
      (24 * ((compile (c.drop i)).length + 1) * (tree c i).size))
    (right : Visit (compile (c.drop j)) (encodeTree (tree c j))
      (24 * ((compile (c.drop j)).length + 1) * (tree c j).size)) :
    Visit (compile (.gate d i j :: c)) (encodeTree (join d (tree c i) (tree c j)))
      (24 * ((compile (.gate d i j :: c)).length + 1) * (join d (tree c i) (tree c j)).size) := by
  have e := call_at (span_literal [true, d]) left (visit_literal _ (compile c))
  rw [← List.append_assoc] at e
  have e' := call_at (.addr _ (span_literal [true, d])) right e
  have he : encodeTree (join d (tree c i) (tree c j)) =
      ([true, d] ++ encodeTree (tree c i)) ++ encodeTree (tree c j) := by
    cases d <;> simp [join, encodeTree]
  have hs : (join d (tree c i) (tree c j)).size = (tree c i).size + (tree c j).size + 1 := by
    cases d <;> rfl
  rw [he, hs, compile, row, List.append_assoc]
  apply e'.mono
  have sub (m : ℕ) : (compile (c.drop m)).length ≤ (compile c).length := by
    obtain ⟨p, hp, _⟩ := locate c m
    rw [hp, List.length_append]
    omega
  have subtime (m : ℕ) :
      24 * ((compile (c.drop m)).length + 1) * (tree c m).size ≤
        24 * ((compile (.gate d i j :: c)).length + 1) * (tree c m).size := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    rw [compile, List.length_append]
    have := sub m
    omega
  have h1 := subtime i
  have h2 := subtime j
  simp only [compile, row, List.length_append, List.length_cons, List.length_nil,
    length_literal, length_jump, Nat.add_assoc] at h1 h2 ⊢
  rw [Nat.mul_add _ (tree c i).size, Nat.mul_add _ (tree c j).size, mul_one]
  omega

theorem visit (c : Circuit n) (i : ℕ) :
    Visit (compile (c.drop i)) (encodeTree (tree c i))
      (24 * ((compile (c.drop i)).length + 1) * (tree c i).size) := by
  induction c generalizing i with
  | nil =>
    simp only [List.drop_nil, tree, Formula.size, mul_one]
    simpa [compile] using literal_time (encodeTree (n := n) (.const false)) []
  | cons a c ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      cases a with
      | value b =>
        simp only [List.drop_zero, tree, Formula.size, mul_one, compile, row]
        exact literal_time _ _
      | input j =>
        simp only [List.drop_zero, tree, Formula.size, mul_one, compile, row]
        exact literal_time _ _
      | gate d j k => exact gate_time c d j k (ih j) (ih k)

theorem computes (c : Circuit n) :
    machine.Computes .tape .result (compile c) (encodeTree (tree c 0))
      (24 * ((compile c).length + 1) * (tree c 0).size + (compile c).length + 2) := by
  simpa only [List.drop_zero] using (visit c 0).computes

end Circuit

end ExplicitMajority.Printer
