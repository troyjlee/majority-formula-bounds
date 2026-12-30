import ExplicitMajority.Round.Step

/-!
# Assembly with fixed initialization, side dimensions and final readout

This leaves three inputs to construct. They are a graph family with successful
spectral checks, a uniform family of rounds with its semantic and cost proofs,
and a polynomial-time machine generating the resulting circuit code.
-/

namespace ExplicitMajority.Round

open Global Global.Scale Filter

structure Algorithm where
  graph : ∀ r : ℕ, Reader.Graph r
  step : ∀ n : ℕ, Step n

namespace Algorithm

variable (Y : Algorithm)

def design : Side.Design where
  wire n := (Y.step n).wire Y.graph
  levels n s := Round.levels (L n) s.t
  graph := Y.graph

theorem kept_prefix (n : ℕ) : Y.design.Prefix n where
  pos s := s.pos
  enough s := keep_le (L n) s.r s.t
  balance s := balanced (L n) s.r s.t
  low _ y h := tail_low y h.1
  high _ y h := tail_high y h.1

def Graphs : Prop := ∀ r, 0 < r → Mixer.certify (Y.graph r) = true

theorem spectral (h : Y.Graphs) (r : ℕ) (hr : 0 < r) : Mixer.Spectral (Y.graph r) :=
  Mixer.certify_sound _ (h r hr)

def Sound : Prop := ∀ᶠ n in atTop, (Y.step n).Preserves

/-- Only the multiplier before copying remains to be estimated. -/
def Prices : Prop :=
  ∃ C : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n : ℕ in atTop,
    let l := L n
    ∃ μ : ℝ, (Y.step n).Charge μ ∧ 0 ≤ μ ∧
      μ ≤ (D l : ℝ) ^ (preCopy + C * ((m l : ℝ) * c l) + η) * (T l : ℝ) ^ (C * m l ^ 3)

theorem valid (hg : Y.Graphs) (hr : Y.Sound) :
    ∀ᶠ n in atTop, (Y.design.wire n).Valid ∧ Y.design.Prefix n := by
  filter_upwards [Init.initialization Y.graph (Y.spectral hg), hr] with n hn hs
  exact ⟨(Y.step n).valid Y.graph (fun t => (hn t).1) hs, Y.kept_prefix n⟩

theorem prices (hp : Y.Prices) : Y.design.Prices := by
  obtain ⟨C,h⟩ := hp
  refine ⟨C+51, fun η hη hη' => ?_⟩
  filter_upwards [h η hη hη', Init.leaf_cost] with n hn hi
  obtain ⟨μ,hμ,hu,hg⟩ := hn
  refine ⟨(B n:ℝ)^51, μ, ⟨fun t => hi _ (Y.graph (B n^t)), hμ⟩, by positivity, hu, ?_, ?_⟩
  · have hb : (1:ℝ) ≤ B n := by exact_mod_cast (show 1 ≤ B n by have := B_ge_two n; omega)
    exact pow_le_pow_right₀ hb (Nat.le_add_left _ _)
  · have ht : (1:ℝ) ≤ T (L n) := by
      exact_mod_cast (show 1 ≤ T (L n) by have := two_le_T (L n); omega)
    have hc : (C:ℝ) ≤ ((C+51:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right C 51
    apply hg.trans
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_D _) (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right hc
        (mul_nonneg (Nat.cast_nonneg _) (c_pos _).le)) _) le_rfl))
      (pow_le_pow_right₀ ht (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (by positivity) (by positivity)

/-- The final proof obligations concern only graphs, one round and circuit generation. -/
theorem explicit (hg : Y.Graphs) (hr : Y.Sound) (hp : Y.Prices) (ht : Y.design.Generates) :
    ∃ build : Builder, Correct build ∧ LeafExponent build alpha ∧ PolyPrinter build :=
  Y.design.explicit (Y.spectral hg) (Y.valid hg hr) (Y.prices hp) ht

end Algorithm

end ExplicitMajority.Round
