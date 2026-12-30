import ExplicitMajority.Threshold

/-!
# Signs and the signed difference

The wires of a layout are split into a low and a high sign; `high w = true` puts the wire `w` on
the high sign. A *mark* is a one on the low sign or a zero on the high sign. `lowOnes` and
`highZeros` count the two kinds of marks, and `signedDiff = lowOnes - highZeros` is the signed
difference `u - w` of the manuscript (§3.1, "Critical layers and marks"). Equation (sign),
`#ones = C + u - w` for `C` slots on each sign, is `weight_eq_highCount_add_signedDiff`: the
number of ones is the number of high wires plus the signed difference.
-/

namespace ExplicitMajority.Global

variable {k : ℕ}

/-- The number of ones on the low sign. -/
def lowOnes (high y : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun w => high w = false ∧ y w = true).card

/-- The number of zeros on the high sign. -/
def highZeros (high y : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun w => high w = true ∧ y w = false).card

/-- The number of wires on the high sign. -/
def highCount (high : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun w => high w = true).card

/-- The signed difference `u - w`: low ones minus high zeros. -/
def signedDiff (high y : Fin k → Bool) : ℤ :=
  (lowOnes high y : ℤ) - highZeros high y

/-- Equation (sign): the number of ones is the number of high wires plus the signed
difference. -/
theorem weight_eq_highCount_add_signedDiff (high y : Fin k → Bool) :
    (weight y : ℤ) = highCount high + signedDiff high y := by
  simp only [weight, highCount, signedDiff, lowOnes, highZeros, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases high w <;> cases y w <;> simp

end ExplicitMajority.Global
