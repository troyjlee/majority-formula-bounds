import ExplicitMajority.Global.Readout

/-!
# A construction that meets the interface

A consistency check on the hypotheses of the conditional global theorem. `copyConstruction`
satisfies `Construction.Sound` (`copyConstruction_sound`) and a cost bound
(`copyConstruction_costBound`), so these interfaces can be met.
- Its layouts are arbitrary sign patterns with a baseline count.
- The initial wiring is the identity on the padded slots, whose first `C₀` slots are low and last
  `C₀` are high.
- A round copies every wire `B d` times.
- The readout is the exact test `weight ≥ #high`, by `atLeast`.

Its formulas are exponentially large, so it says nothing about the exponent.
`copyConstruction_correct` is the correctness of its builder, obtained from
`Construction.correct`. The definition compiles without `noncomputable`. `#print axioms` still
lists `Classical.choice` for it, because the count `highCount` goes through Mathlib's finite-set
library, whose proof terms use it.
-/

namespace ExplicitMajority.Global

open Formula

/-- Layouts of the copy construction: `k` wires with signs `high`, and `r` baselines. -/
structure CopyLay where
  /-- The number of wires. -/
  k : ℕ
  /-- The signs: `true` for the high sign. -/
  high : Fin k → Bool
  /-- The number of baselines. -/
  r : ℕ

/-- The copy construction: identity initialization, rounds that copy every wire `B d` times, and
an exact readout. The budget only asks for at least one baseline. -/
def copyConstruction (P : Params) : Construction P where
  Lay := CopyLay
  size ℓ := ℓ.k
  high ℓ := ℓ.high
  baselines ℓ := ℓ.r
  Budget ℓ _ := 1 ≤ ℓ.r
  initLay t := ⟨2 * P.cap t, fun w => decide (P.cap t ≤ w.val), P.B ^ t⟩
  initWiring _ w := .var w
  roundLay ℓ _ := ⟨P.B * P.d * ℓ.k, fun w => ℓ.high (Fin.modNat w), P.d * ℓ.r⟩
  roundWiring _ _ w := .var (Fin.modNat w)
  readout ℓ _ := atLeast ℓ.k (highCount ℓ.high)

/-- The initial signs put the last `C` of the `2 C` slots on the high sign. -/
theorem highCount_initSigns (C : ℕ) :
    highCount (fun w : Fin (2 * C) => decide (C ≤ w.val)) = C := by
  let g : ℕ → ℕ := fun i => if C ≤ i then 1 else 0
  have hg : ∀ w : Fin (2 * C), (if decide (C ≤ w.val) = true then 1 else 0) = g w := by
    intro w
    simp [g]
  have h1 : ∑ i ∈ Finset.Ico 0 C, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    simp only [g, show ¬C ≤ i by omega, ite_false]
  have h2 : ∑ i ∈ Finset.Ico C (2 * C), g i = C := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [g, show C ≤ i by omega, ite_true]
  rw [highCount, Finset.card_filter, Finset.sum_congr rfl fun w _ => hg w,
    Fin.sum_univ_eq_sum_range g (2 * C), Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive g (Nat.zero_le C) (by omega : C ≤ 2 * C), h1, h2, zero_add]

/-- Summing over the `m` copies of every index (`Fin.modNat` sends a copy to its index). -/
theorem sum_copy {M : Type*} [AddCommMonoid M] {m k : ℕ} (f : Fin k → M) :
    ∑ w : Fin (m * k), f (Fin.modNat w) = m • ∑ j, f j := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm (fun w => f (Fin.modNat w))
      (fun x : Fin m × Fin k => f x.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ]

theorem card_filter_copy {m k : ℕ} (Q : Fin k → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun w : Fin (m * k) => Q (Fin.modNat w)).card =
      m * (Finset.univ.filter Q).card := by
  simp only [Finset.card_filter]
  rw [sum_copy (m := m) (fun j => if Q j then 1 else 0), smul_eq_mul]

/-- Copying every wire `m` times multiplies the signed difference by `m`. -/
theorem signedDiff_copy {m k : ℕ} (high y : Fin k → Bool) :
    signedDiff (fun w : Fin (m * k) => high (Fin.modNat w))
      (fun w => y (Fin.modNat w)) = (m : ℤ) * signedDiff high y := by
  simp only [signedDiff, lowOnes, highZeros]
  rw [card_filter_copy (fun j => high j = false ∧ y j = true),
    card_filter_copy (fun j => high j = true ∧ y j = false)]
  push_cast
  ring

/-- The copy construction meets the semantic hypotheses of the conditional global theorem. -/
theorem copyConstruction_sound (P : Params) : (copyConstruction P).Sound where
  init_baselines _ := rfl
  init_sound t p _ := by
    refine ⟨Nat.one_le_pow _ _ (by have := P.two_le_B; omega), ?_⟩
    show signedDiff (fun w : Fin (2 * P.cap t) => decide (P.cap t ≤ w.val)) p = _
    have h := weight_eq_highCount_add_signedDiff
      (fun w : Fin (2 * P.cap t) => decide (P.cap t ≤ w.val)) p
    rw [highCount_initSigns] at h
    omega
  round_baselines _ _ := rfl
  round_sound ℓ c y hB _ := by
    refine ⟨?_, ?_⟩
    · show 1 ≤ P.d * ℓ.r
      have hd := P.one_le_d
      have hr : 1 ≤ ℓ.r := hB
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact signedDiff_copy (m := P.B * P.d) ℓ.high y
  readout_accept ℓ _ y _ hσ := by
    have h1 := eval_atLeast ℓ.k (highCount ℓ.high) y
    have h := weight_eq_highCount_add_signedDiff ℓ.high y
    have hσ' : signedDiff ℓ.high y = 0 := hσ
    have h2 : highCount ℓ.high ≤ weight (n := ℓ.k) y := by omega
    exact h1.trans (decide_eq_true h2)
  readout_reject ℓ _ y hB hσ := by
    have h1 := eval_atLeast ℓ.k (highCount ℓ.high) y
    have h := weight_eq_highCount_add_signedDiff ℓ.high y
    have hσ' : signedDiff ℓ.high y = -(ℓ.r : ℤ) := hσ
    have hB' : 1 ≤ ℓ.r := hB
    have h2 : ¬highCount ℓ.high ≤ weight (n := ℓ.k) y := by omega
    exact h1.trans (decide_eq_false h2)

/-- The copy construction meets the cost hypotheses, with `κ₀ = 2`, `μ = 1` and the exponential
readout multiplier `2^k`. -/
theorem copyConstruction_costBound (P : Params) :
    (copyConstruction P).CostBound 2 1 (fun ℓ : CopyLay => (2 : ℝ) ^ ℓ.k) where
  init_cost t := by
    show (∑ w : Fin (2 * P.cap t),
      (((Formula.var w : Formula (Fin (2 * P.cap t))).leaves : ℕ) : ℝ)) ≤ 2 * (P.cap t : ℝ)
    simp
  round_cost ℓ c := by
    have h := sum_copy (m := P.B * P.d) (fun j : Fin ℓ.k => ((c j : ℕ) : ℝ))
    rw [nsmul_eq_mul] at h
    refine le_of_eq ?_
    rw [mul_one]
    exact h
  readout_cost ℓ c := by
    show (((atLeast ℓ.k (highCount ℓ.high)).charge c : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ.k * ∑ w, (c w : ℝ)
    calc _ ≤ ((atLeast ℓ.k (highCount ℓ.high)).leaves : ℝ) * ∑ w, (c w : ℝ) :=
          charge_le_leaves_mul_sum c _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (leaves_atLeast_lt _ _).le)
          (Finset.sum_nonneg fun _ _ => by positivity)

/-- **The hypotheses are consistent.** The copy construction is sound, so the conditional global
theorem makes its builder correct. -/
theorem copyConstruction_correct (P : Params) : Correct (copyConstruction P).build :=
  (copyConstruction P).correct (copyConstruction_sound P)

end ExplicitMajority.Global
