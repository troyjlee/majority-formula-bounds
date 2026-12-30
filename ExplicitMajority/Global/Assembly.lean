import ExplicitMajority.Global.Population

/-!
# Assembling the threshold formula with a concrete density reader

The data here stop at the wiring of a round and the specification of which wires
to keep. The reader is built from the same family of matchings at every arity.
A separate hypothesis concerns the time to generate the shared circuit.
-/

namespace ExplicitMajority.Global

open Filter Scale

/-- The portion of the round invariants used by the final readout. -/
structure Retained {P : Params} (W : Wiring P) (G : ℕ) (keep : W.Lay → ℕ) : Prop where
  geometry : ∀ ℓ, ReadoutGeometry G (W.high ℓ) (W.baselines ℓ) (keep ℓ)
  low : ∀ ℓ y, W.Budget ℓ y → 4 * omittedLowOnes (keep ℓ) (W.high ℓ) y ≤ W.baselines ℓ
  high : ∀ ℓ y, W.Budget ℓ y → 4 * omittedHighZeros (keep ℓ) (W.high ℓ) y ≤ W.baselines ℓ

/-- Wires, layouts and matchings. These data have no dependence on the allowed
slack in the final exponent. -/
structure Scheme where
  cutoff : ℕ
  params : ℕ → Params
  wire : (n : ℕ) → Wiring (params n)
  keep : (n : ℕ) → (wire n).Lay → ℕ
  graph : ∀ r : ℕ, Reader.Graph r

namespace Scheme

variable (S : Scheme)

/-- Attach the shrinking density reader to the specified wires. -/
def construction (n : ℕ) : Construction (S.params n) where
  toWiring := S.wire n
  readout ℓ cost := densityReadout ((Reader.params n).read S.graph)
    (S.keep n ℓ) ((S.wire n).baselines ℓ) cost

def build : Builder := fun n j =>
  if S.cutoff ≤ n then (S.construction n).build n j else naiveBuilder n j

/-- Obligations about states, the retained population, and the fixed matchings. -/
structure Valid : Prop where
  large : ∀ n ≥ S.cutoff, 480 ≤ L n
  base : ∀ n ≥ S.cutoff, (S.params n).B = B n
  spectral : ∀ r, 0 < r → Mixer.Spectral (S.graph r)
  rounds : ∀ n ≥ S.cutoff, (S.wire n).Valid
  kept : ∀ n ≥ S.cutoff, Retained (S.wire n) (B n ^ 6) (S.keep n)

/-- Only initialization and pre-copy round costs remain at this interface. -/
def Costs : Prop :=
  ∃ C : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n : ℕ in atTop,
    let l := L n
    let P := S.params n
    ∃ κ μ : ℝ, (S.wire n).Charges κ μ ∧ 0 ≤ κ ∧ 0 ≤ μ ∧
      κ * P.P₀ ≤ (P.B : ℝ)^C ∧
      (P.d : ℝ) ≤ (D l : ℝ) ^ (tau + η) ∧
      μ ≤ (D l : ℝ) ^ (preCopy + C * ((m l : ℝ) * c l) + η) * (T l : ℝ) ^ (C * m l ^ 3)

theorem sound (h : S.Valid) (n : ℕ) (hn : S.cutoff ≤ n) : (S.construction n).Sound := by
  have hG : 0 < B n ^ 6 := by have := B_ge_two n; positivity
  have hd := Reader.degrees (h.large n hn) hG le_rfl
  have hr := (Reader.params n).isDensityReader h.spectral hd
  have hk := h.kept n hn
  exact {
    toValid := h.rounds n hn
    readout_accept := fun ℓ cost y hy he =>
      densityReadout_accept hr (hk.geometry ℓ) cost y (hk.low ℓ y hy) he
    readout_reject := fun ℓ cost y hy he =>
      densityReadout_reject hr (hk.geometry ℓ) cost y (hk.high ℓ y hy) he
  }

def family (h : S.Valid) : Family where
  cutoff := S.cutoff
  params := S.params
  wire := S.construction
  base := h.base
  sound := S.sound h

theorem correct (h : S.Valid) : Correct S.build := (S.family h).correct

private theorem enlarge {l C : ℕ} {ξ η μ : ℝ} (hx : ξ ≤ η)
    (h : μ ≤ (D l : ℝ) ^ (preCopy + C * ((m l : ℝ) * c l) + ξ) *
      (T l : ℝ) ^ (C * m l ^ 3)) :
    μ ≤ (D l : ℝ) ^ (preCopy + ((C + 129 : ℕ) : ℝ) * ((m l : ℝ) * c l) + η) *
      (T l : ℝ) ^ ((C + 129) * m l ^ 3) := by
  have ht : (1 : ℝ) ≤ T l := by exact_mod_cast (show 1 ≤ T l by have := two_le_T l; omega)
  have hc : (C : ℝ) ≤ ((C + 129 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right C 129
  apply h.trans
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (one_le_D _) (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right hc
        (mul_nonneg (Nat.cast_nonneg _) (c_pos l).le)) _) hx))
    (pow_le_pow_right₀ ht (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (by positivity) (by positivity)

theorem localBounds (h : S.Valid) (costs : S.Costs) : (S.family h).LocalBounds := by
  obtain ⟨C, hC⟩ := costs
  refine ⟨C + 129, fun η hη => ?_⟩
  let ξ := min η 1
  have hx : 0 < ξ := lt_min hη one_pos
  have h1 : ξ ≤ 1 := min_le_right _ _
  have hxη : ξ ≤ η := min_le_left _ _
  filter_upwards [eventually_ge_atTop S.cutoff, eventually_ge_atTop 1, hC ξ hx h1,
    Reader.reader S.graph h.spectral, Reader.price_le hη, B_le_log_log,
    L_atTop.eventually (D_le_rpow one_pos)] with n hn hn1 hloc hr hp hb hd
  obtain ⟨κ, μ, hc, hk, hm, hi, hg, hu⟩ := hloc
  let K := S.construction n
  let ρ := fun ℓ : K.Lay => Reader.price n (S.keep n ℓ + K.baselines ℓ)
  have nonneg (r : ℕ) : 0 ≤ Reader.price n r := by unfold Reader.price; positivity
  have hread := hr (B n ^ 6) (by have := B_ge_two n; positivity) le_rfl
  have hkeep := h.kept n hn
  have hcost : K.CostBound κ μ ρ := {
    toCharges := hc
    readout_cost := fun ℓ cost => densityReadout_cost hread _ _ (hkeep.geometry ℓ).keep_le
      (nonneg _) cost
  }
  have hb' : (S.params n).B ≤ n := (h.base n hn).le.trans
    (hb.trans ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _)))
  have hd' : (S.params n).d ≤ (S.params n).B ^ 4 := by
    rw [h.base n hn]
    exact d_le h1 hd hg
  exact ⟨κ, μ, ρ, hcost, hm, fun _ => nonneg _,
    hg.trans (Real.rpow_le_rpow_of_exponent_le (one_le_D _) (by linarith)),
    enlarge hxη hu, K.end_charge (S.sound h n hn) hn1 (h.base n hn) hb' hd'
      (hkeep.geometry _) hk hi hp⟩

theorem leafExponent (h : S.Valid) (costs : S.Costs) : LeafExponent S.build alpha :=
  (S.family h).leafExponent (S.localBounds h costs)

/-- The remaining assumptions are the graph and round data with their local
guarantees and a polynomial-time generator for the shared circuit. -/
theorem explicit_of_scheme (h : S.Valid) (costs : S.Costs) (gen : Printer.PolyCircuit S.build) :
    ∃ build : Builder, Correct build ∧ LeafExponent build alpha ∧ PolyPrinter build :=
  ⟨S.build, S.correct h, S.leafExponent h costs, gen.polyPrinter (S.leafExponent h costs)⟩

end Scheme

end ExplicitMajority.Global
