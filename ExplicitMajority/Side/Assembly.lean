import ExplicitMajority.Side.Population
import ExplicitMajority.Printer.Finite

/-!
# Reducing the explicit theorem to local obligations

Fix the dimensions and the retained prefix. The hypotheses left for a design
concern its wiring, the actual side budgets, the two local charges, its graph
family and the machine that produces the shared circuit for large arities.
-/

namespace ExplicitMajority.Side

open Global Scale Printer Schedule.Exact Filter

structure Design where
  wire : (n : ℕ) → Wiring (params n)
  levels : (n : ℕ) → (wire n).Lay → ℕ
  graph : ∀ r : ℕ, Reader.Graph r

namespace Design

variable (Y : Design)

def keep (n : ℕ) (p : (Y.wire n).Lay) :=
  slots (L n) ((Y.wire n).baselines p) (min (Y.levels n p) (2*depth (L n)))

def scheme (N : ℕ) : Scheme where
  cutoff := N
  params := params
  wire := Y.wire
  keep := Y.keep
  graph := Y.graph

/-- The wire order places complete levels of both signs in the retained prefix.
The omitted marks are covered by the individual side budgets. -/
structure Prefix (n : ℕ) : Prop where
  pos : ∀ p, 0 < (Y.wire n).baselines p
  enough : ∀ p, Y.keep n p ≤ (Y.wire n).size p
  balance : ∀ p,
    (Finset.univ.filter fun w => w.val < Y.keep n p ∧ (Y.wire n).high p w = true).card =
    (Finset.univ.filter fun w => w.val < Y.keep n p ∧ (Y.wire n).high p w = false).card
  low : ∀ p y, (Y.wire n).Budget p y →
    TailBudget (L n) ((Y.wire n).baselines p) (2*depth (L n))
      (omittedLowOnes (Y.keep n p) ((Y.wire n).high p) y)
  high : ∀ p y, (Y.wire n).Budget p y →
    TailBudget (L n) ((Y.wire n).baselines p) (2*depth (L n))
      (omittedHighZeros (Y.keep n p) ((Y.wire n).high p) y)

theorem retained {n : ℕ} (hl : 4096 ≤ L n) (h : Y.Prefix n) :
    Retained (Y.wire n) (B n ^ 6) (Y.keep n) where
  geometry p := ⟨h.enough p, h.balance p, kept_bound hl (min_le_right _ _) _, h.pos p⟩
  low p y hy := omitted hl (h.low p y hy)
  high p y hy := omitted hl (h.high p y hy)

/-- Only the initialization and the multiplier before copying need a local bound. -/
def Prices : Prop :=
  ∃ C : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n : ℕ in atTop,
    let l := L n
    ∃ κ μ : ℝ, (Y.wire n).Charges κ μ ∧ 0 ≤ κ ∧ 0 ≤ μ ∧
      κ ≤ (B n : ℝ)^C ∧
      μ ≤ (D l : ℝ) ^ (preCopy + C * ((m l : ℝ) * c l) + η) * (T l : ℝ) ^ (C * m l ^ 3)

theorem costs (hp : Y.Prices) (N : ℕ) : (Y.scheme N).Costs := by
  obtain ⟨C,hC⟩ := hp
  refine ⟨C+3, fun η hη hη' => ?_⟩
  filter_upwards [hC η hη hη', copies_le hη, L_atTop.eventually (eventually_ge_atTop 4096)]
    with n hn hd hl
  obtain ⟨κ, μ, hch, hκ, hμ, hinit, hround⟩ := hn
  refine ⟨κ, μ, hch, hκ, hμ, ?_, hd, ?_⟩
  · change κ * (P₀ (L n) : ℝ) ≤ (B n : ℝ)^(C+3)
    rw [pow_add]
    have he : P₀ (L n) ≤ B n ^ 3 := (sizes hl).2.2.2.1.trans (sizes hl).2.2.2.2
    exact mul_le_mul hinit (by exact_mod_cast he) (by positivity) (by positivity)
  · have ht : (1 : ℝ) ≤ T (L n) := by
      exact_mod_cast (show 1 ≤ T (L n) by have := two_le_T (L n); omega)
    have hc : (C : ℝ) ≤ ((C + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right C 3
    apply hround.trans
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_D _) (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right hc
        (mul_nonneg (Nat.cast_nonneg _) (c_pos _).le)) _) le_rfl))
      (pow_le_pow_right₀ ht (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (by positivity) (by positivity)

theorem valid (hs : ∀ r, 0 < r → Mixer.Spectral (Y.graph r))
    (hr : ∀ᶠ n in atTop, (Y.wire n).Valid ∧ Y.Prefix n) : ∃ N, (Y.scheme N).Valid := by
  obtain ⟨N,h⟩ := eventually_atTop.mp
    (hr.and (L_atTop.eventually (eventually_ge_atTop 4096)))
  exact ⟨N, {
    large := fun n hn => le_trans (by decide : 480 ≤ 4096) (h n hn).2
    base := fun _ _ => rfl
    spectral := hs
    rounds := fun n hn => (h n hn).1.1
    kept := fun n hn => Y.retained (h n hn).2 (h n hn).1.2
  }⟩

def Generates : Prop :=
  ∃ (A : Program Unfold.Stack) (i : Unfold.Stack) (p : Polynomial ℕ),
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, A.Computes i .tape (encodeQuery ⟨n, j⟩)
      (((Y.scheme 0).construction n).circuit n j).compile (p.eval (encodeQuery ⟨n, j⟩).length)

/-- The four hypotheses are independent of the small-input cutoff. -/
theorem explicit (hs : ∀ r, 0 < r → Mixer.Spectral (Y.graph r))
    (hr : ∀ᶠ n in atTop, (Y.wire n).Valid ∧ Y.Prefix n) (hp : Y.Prices) (ht : Y.Generates) :
    ∃ build : Builder, Correct build ∧ LeafExponent build alpha ∧ PolyPrinter build := by
  obtain ⟨N,hN⟩ := Y.valid hs hr
  obtain ⟨A,i,p,ha⟩ := ht
  exact ⟨_, (Y.scheme N).explicit_of_generator hN (Y.costs hp N)
    ((Y.scheme N).generationTime_of_eventually A i p ha)⟩

end Design
end ExplicitMajority.Side
