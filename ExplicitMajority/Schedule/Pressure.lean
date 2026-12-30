import ExplicitMajority.Schedule.BinaryLog
import ExplicitMajority.Schedule.Prices
import ExplicitMajority.Return.Instance
import ExplicitMajority.Return.Price

/-!
# Soundness of the pressure certificates

A witness allocates an integer number of units of 2⁻⁶⁰ to each summand. We check
the total allocation and a one-sided logarithm inequality for each digit. Choosing
a lower bound on γ in the first denominator makes the test stricter.
-/

namespace ExplicitMajority.Schedule.Pressure

open Real BinaryLog

def test (q d s z : ℕ) (a b : ℚ) : Bool :=
  decide (0 < q ∧ 0 < d ∧ 0 < s ∧ 0 < z ∧ 0 ≤ a ∧ 0 ≤ b ∧
    hi s - lo q - (a * lo q + b * lo d) ≤ (1 + b) * approx false z)

theorem test_sound {q d s z : ℕ} {a b : ℚ} {A : ℝ} (ha : (a:ℝ) ≤ A)
    (h : test q d s z a b = true) :
    (((s : ℝ) / q) / ((q : ℝ)^A * (d : ℝ)^(b:ℝ))) ^ (1 / (1 + (b:ℝ))) ≤ (z : ℝ) / unit := by
  simp only [test, decide_eq_true_eq] at h
  obtain ⟨hq, hd, hs, hz, h₀, h₁, he⟩ := h
  have h₀' : (0:ℝ) ≤ a := by exact_mod_cast h₀
  have h₁' : (0:ℝ) ≤ b := by exact_mod_cast h₁
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hu := unit_pos
  have hq' : 0 < (q:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hq0 := (integer q hq).1
  have hq1 := mul_le_mul_of_nonneg_left hq0 h₀'
  have hq2 := mul_le_mul_of_nonneg_right ha (log_natCast_nonneg q)
  have hd0 := mul_le_mul_of_nonneg_left (integer d hd).1 h₁'
  have hs0 := (integer s hs).2
  have hz0 := mul_le_mul_of_nonneg_left (scaled z hz).1 (show 0 ≤ 1+(b:ℝ) by positivity)
  have ht := Rat.cast_le (K := ℝ) |>.mpr he
  push_cast at ht
  have ht' := mul_le_mul_of_nonneg_right ht h2.le
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hq', log_rpow hd', one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

variable {q : ℕ}

def check (size weight : Fin q → ℕ) (a b : ℚ) (zs : List ℕ) : Bool :=
  let z := fun i : Fin q => zs.getD i.val 0
  decide ((List.ofFn z).sum ≤ unit) &&
    (List.finRange q).all (fun i => test q (weight i) (size i) (z i) a b)

theorem check_sound {size weight : Fin q → ℕ} {a b : ℚ} {zs : List ℕ} {A : ℝ}
    (ha : (a:ℝ) ≤ A) (h : check size weight a b zs = true) :
    ∑ i, (((size i : ℝ) / q) / ((q:ℝ)^A * (weight i : ℝ)^(b:ℝ))) ^ (1/(1 + (b:ℝ))) ≤ 1 := by
  let z := fun i : Fin q => zs.getD i.val 0
  have hu := unit_pos
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.sum_ofFn, List.all_eq_true] at h
  calc
    _ ≤ ∑ i, (z i : ℝ) / unit := Finset.sum_le_sum fun i _ =>
      test_sound ha (h.2 i (List.mem_finRange _))
    _ ≤ 1 := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast h.1

def gammaLo : ℚ := 5.270559453959663797

/-- Both premises of the return price theorem for the actual digit operation. -/
structure Certified (D : DigitOp (Fin q)) (b w : ℚ) : Prop where
  beta : ∑ i, (((D.f i).leaves / q : ℝ) / ((q:ℝ)^γ * (D.d i : ℝ)^(b:ℝ))) ^
    (1 / (1+(b:ℝ))) ≤ 1
  omega : ∑ i, (((D.f i).leaves / q : ℝ) / ((q:ℝ) * D.d i)^(w:ℝ)) ^
    (1 / (1+(w:ℝ))) ≤ 1

theorem certify (D : DigitOp (Fin q)) (s d : Fin q → ℕ)
    (hs : ∀ i, (D.f i).leaves = s i) (hd : ∀ i, D.d i = d i)
    {b w : ℚ} {zb zw : List ℕ} (hb : check s d gammaLo b zb = true)
    (hw : check s d w w zw = true) : Certified D b w := by
  have hg : (gammaLo : ℝ) ≤ γ := by
    norm_num [gammaLo]
    linarith [gamma_bounds.1]
  constructor
  · simp only [hs, hd]
    exact check_sound hg hb
  · simp only [hs, hd, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact check_sound le_rfl hw

end ExplicitMajority.Schedule.Pressure
