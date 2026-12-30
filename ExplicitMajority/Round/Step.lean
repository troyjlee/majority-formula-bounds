import ExplicitMajority.Round.Marks
import ExplicitMajority.Mixer.Certificate

/-!
# One round between fixed layouts

The baseline count and number of side levels are prescribed. The variable data
of a layout describe its lists and lane order. A step can choose these data and
its wiring from the costs, before any Boolean assignment is known.
-/

namespace ExplicitMajority.Round

open Global Global.Scale

structure State (M : Type) where
  r : ℕ
  pos : 0 < r
  t : ℕ
  data : M

abbrev Wires (n : ℕ) {M : Type} (s : State M) := Fin (size (L n) s.r s.t)

abbrev Targets (n : ℕ) {M : Type} (s : State M) :=
  Fin (size (L n) ((Side.params n).d*s.r) (s.t+1))

structure Step (n : ℕ) where
  Meta : Type
  start : ℕ → Meta
  invariant : (r t : ℕ) → Meta → (Fin (size (L n) r (t+1)) → Bool) → Prop
  order : (s : State Meta) → (Wires n s → ℕ) → Meta
  gate : (s : State Meta) → (Wires n s → ℕ) → Targets n s → Formula (Wires n s)

namespace Step

variable {n : ℕ} (R : Step n)

def init (t : ℕ) : State R.Meta :=
  ⟨B n ^ t, Nat.pow_pos (by have := B_ge_two n; omega), 0, R.start t⟩

def next (s : State R.Meta) (c : Wires n s → ℕ) : State R.Meta :=
  ⟨(Side.params n).d * s.r, Nat.mul_pos (Side.params n).one_le_d s.pos, s.t+1, R.order s c⟩

def invariantAt (r : ℕ) (a : R.Meta) : (t : ℕ) → (Fin (size (L n) r t) → Bool) → Prop
  | 0 => Init.Budget (L n) r
  | t+1 => R.invariant r t a

def ok (s : State R.Meta) (y : Wires n s → Bool) :=
  SideBounds y ∧ R.invariantAt s.r s.data s.t y

/-- The semantic part of the round lemma, for one fixed choice of gates. -/
def Preserves : Prop :=
  ∀ (s : State R.Meta) (c : Wires n s → ℕ) (y : Wires n s → Bool),
    R.ok s y → |signedDiff (high (L n) s.r s.t) y| ≤ s.r →
    let z := fun w => (R.gate s c w).eval y
    R.ok (R.next s c) z ∧
      signedDiff (high (L n) ((Side.params n).d*s.r) (s.t+1)) z =
        ((B n * (Side.params n).d : ℕ) : ℤ) * signedDiff (high (L n) s.r s.t) y

def Charge (μ : ℝ) : Prop :=
  ∀ (s : State R.Meta) (c : Wires n s → ℕ),
    (∑ w, (((R.gate s c w).charge c : ℕ) : ℝ)) ≤
      ((B n * (Side.params n).d : ℕ) : ℝ) * μ * ∑ w, (c w : ℝ)

def wire (graph : ∀ r : ℕ, Reader.Graph r) : Wiring (Side.params n) where
  Lay := State R.Meta
  baselines s := s.r
  size s := Round.size (L n) s.r s.t
  high s := Round.high (L n) s.r s.t
  Budget := R.ok
  initLay := R.init
  initWiring t := Init.wiring (L n) (graph (B n ^ t))
  roundLay := R.next
  roundWiring := R.gate

theorem valid (graph : ∀ r : ℕ, Reader.Graph r)
    (hi : ∀ t : ℕ, ∀ x : Fin (2*(Side.params n).cap t) → Bool,
      weight x = (Side.params n).cap t ∨ weight x+1 = (Side.params n).cap t →
      let y := fun w => (Init.wiring (L n) (graph (B n^t)) w).eval x
      Init.Budget (L n) (B n^t) y ∧
        signedDiff (Init.sign (Side.P₀ (L n)) (B n^t)) y =
          (weight x:ℤ) - ↑((Side.params n).cap t))
    (hr : R.Preserves) : (R.wire graph).Valid where
  init_baselines _ := rfl
  init_sound t x hx := by
    exact ⟨⟨fun _ i h => by change i < Side.block (L n)*0 at h; omega,
      (hi t x hx).1⟩, (hi t x hx).2⟩
  round_baselines _ _ := rfl
  round_sound := hr

end Step

end ExplicitMajority.Round
