import ExplicitMajority.Threshold
import ExplicitMajority.Formula.Simplify
import Mathlib.Computability.TuringMachine.Computable

/-!
# Bit interface for a uniform threshold printer

The input gives the arity in unary, a zero delimiter, and the one-based rank in binary.
The output is a prefix tree with zero-based variable labels. Both use fixed-width,
least-significant-bit-first numerals. The decoders work on arbitrary trailing bits.
-/

namespace ExplicitMajority

abbrev Query := (n : ℕ) × Fin n

namespace Printer

def width (n : ℕ) := Nat.log 2 n + 1

def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: bits w (x / 2)

def readBits : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, s => some (0, s)
  | _ + 1, [] => none
  | w + 1, b :: s => do
    let (x, t) ← readBits w s
    return (2*x + b.toNat, t)

@[simp] theorem length_bits (w x : ℕ) : (bits w x).length = w := by
  induction w generalizing x <;> simp_all [bits]

theorem readBits_bits (w x : ℕ) (s : List Bool) (h : x < 2^w) :
    readBits w (bits w x ++ s) = some (x, s) := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero] at h
    have : x = 0 := by omega
    simp [bits, readBits, this]
  | succ w ih =>
    rw [pow_succ] at h
    simp only [bits, List.cons_append, readBits, ih (x/2) (by omega)]
    by_cases hb : x % 2 = 1 <;> simp [hb] <;> omega

def encodeQuery (q : Query) : List Bool :=
  List.replicate q.1 true ++ false :: bits (width q.1) (q.2.val + 1)

def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: s => some (0, s)
  | true :: s => (readUnary s).map fun p => (p.1 + 1, p.2)

theorem readUnary_replicate (n : ℕ) (s : List Bool) :
    readUnary (List.replicate n true ++ false :: s) = some (n, s) := by
  induction n <;> simp_all [List.replicate_succ, readUnary]

def readQuery (s : List Bool) : Option (Query × List Bool) := do
  let (n, t) ← readUnary s
  let (j, u) ← readBits (width n) t
  if h : 0 < j ∧ j ≤ n then
    return (⟨n, ⟨j - 1, by omega⟩⟩, u)
  else none

theorem readQuery_encodeQuery (q : Query) (s : List Bool) :
    readQuery (encodeQuery q ++ s) = some (q, s) := by
  rcases q with ⟨n, j⟩
  have hj := j.isLt
  have hl : j.val + 1 < 2 ^ width n :=
    lt_of_le_of_lt hj (Nat.lt_pow_succ_log_self (by decide) n)
  simp [readQuery, encodeQuery, readUnary_replicate, readBits_bits _ _ _ hl, hj]

theorem length_encodeQuery (q : Query) :
    (encodeQuery q).length = q.1 + 1 + width q.1 := by
  simp [encodeQuery]
  omega

/-- A variable has tag 00, a constant 01, conjunction 10 and disjunction 11. -/
def encodeTree {n : ℕ} : Formula (Fin n) → List Bool
  | .var i => false :: false :: bits (width n) i.val
  | .const b => [false, true, b]
  | .and f g => true :: false :: (encodeTree f ++ encodeTree g)
  | .or f g => true :: true :: (encodeTree f ++ encodeTree g)

def readTree (n : ℕ) : ℕ → List Bool → Option (Formula (Fin n) × List Bool)
  | _ + 1, false :: false :: s => do
    let (i, t) ← readBits (width n) s
    if hi : i < n then return (.var ⟨i, hi⟩, t) else none
  | _ + 1, false :: true :: b :: s => some (.const b, s)
  | fuel + 1, true :: b :: s => do
    let (f, t) ← readTree n fuel s
    let (g, u) ← readTree n fuel t
    return (if b then .or f g else .and f g, u)
  | _, _ => none

theorem readTree_encodeTree {n : ℕ} (f : Formula (Fin n)) (s : List Bool) (fuel : ℕ)
    (h : f.size ≤ fuel) : readTree n fuel (encodeTree f ++ s) = some (f, s) := by
  induction f generalizing fuel s with
  | var i =>
    have hl : i.val < 2 ^ width n := i.isLt.trans (Nat.lt_pow_succ_log_self (by decide) n)
    cases fuel
    · simp at h
    · simp [encodeTree, readTree, readBits_bits _ _ _ hl, i.isLt]
  | const b => cases fuel <;> simp_all [readTree, encodeTree]
  | and f g hf hg | or f g hf hg =>
    simp only [Formula.size] at h
    cases fuel with
    | zero => omega
    | succ k =>
      simp [encodeTree, readTree, hf _ k (by omega), hg _ k (by omega)]

theorem size_le_length {n : ℕ} (f : Formula (Fin n)) : f.size ≤ (encodeTree f).length := by
  induction f <;> simp [encodeTree] <;> omega

def decodeTree (n : ℕ) (s : List Bool) : Option (Formula (Fin n)) := do
  let (f, t) ← readTree n s.length s
  if t.isEmpty then return f else none

@[simp] theorem decodeTree_encodeTree {n : ℕ} (f : Formula (Fin n)) :
    decodeTree n (encodeTree f) = some f := by
  have h := readTree_encodeTree f [] _ (size_le_length f)
  simp only [List.append_nil] at h
  simp [decodeTree, h]

theorem length_encodeTree {n : ℕ} (f : Formula (Fin n)) :
    (encodeTree f).length ≤ f.size * (width n + 2) := by
  induction f with
  | var i => simp [encodeTree]
  | const b => simp [encodeTree, width]
  | and f g hf hg | or f g hf hg =>
    simp only [Formula.size, encodeTree, List.length_cons, List.length_append, add_mul, one_mul]
    omega

def output (build : Builder) (q : Query) := encodeTree (build q.1 q.2).simplify

theorem length_output (build : Builder) (q : Query) :
    (output build q).length ≤ (2 * (build q.1 q.2).leaves + 1) * (Nat.log 2 q.1 + 3) := by
  refine (length_encodeTree _).trans (Nat.mul_le_mul_right _ ?_)
  exact (Formula.size_le_of_normal (Formula.normal_simplify _)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Formula.leaves_simplify_le _)) _)

theorem output_correct {build : Builder} (h : Correct build) (q : Query) (x : Fin q.1 → Bool) :
    (decodeTree q.1 (output build q)).map (fun f => f.eval x) =
      some (decide (q.2.val + 1 ≤ weight x)) := by
  simp [output, h q.1 q.2 x]

end Printer

/-- A single finite-alphabet, finite-control deterministic machine for every query.
The polynomial counts TM2 steps on the actual bit encoding of the query. -/
def PolyPrinter (build : Builder) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime Printer.encodeQuery id (Printer.output build),
    ∀ k, Finite (M.tm.Γ k)

end ExplicitMajority
