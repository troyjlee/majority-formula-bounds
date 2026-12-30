import ExplicitMajority.Schedule.Tail
import ExplicitMajority.Routing.Scales
import ExplicitMajority.Global.Slack

/-!
# The finite five-contraction schedule and the signed routing induction

Here l is the integer log₂ B. The normalized c = 0 schedule is corrected by the
finite geometric sum. The resulting widths have the exact terminal values and the
actual five decrements. We instantiate the routing relations including the losses.
-/

namespace ExplicitMajority.Schedule

open Global.Scale Routing Filter
noncomputable section

def delta (i : ℕ) : ℝ := v * drop i

theorem v_pos : 0 < v := by linarith [v_bounds.1]

theorem drop_nonneg (i : ℕ) : 0 ≤ drop i := by
  unfold drop
  split <;> norm_num

theorem delta_nonneg (i : ℕ) : 0 ≤ delta i :=
  mul_nonneg v_pos.le (by exact_mod_cast drop_nonneg i)

theorem delta_even (i : ℕ) (hi : i%2 = 0) : delta i = 0 := by
  have h : drop i = 0 := by
    unfold drop
    split <;> first | rfl | omega
  simp [delta, h]

/-- The limiting width in the original units. -/
def limitU (i : ℕ) : ℝ := if i = 1 then 1 else v * u i

/-- The geometric correction keeps the first two widths and ends at zero. -/
def U (l i : ℕ) : ℝ := limitU i - (1 - ((2 : ℝ) ^ (i-2))⁻¹) * c l

theorem U_one (l : ℕ) : U l 1 = 1 := by simp [U, limitU]

theorem U_two (l : ℕ) : U l 2 = v := by norm_num [U, limitU, u]

theorem limitU_step (i : ℕ) (hi : 2 ≤ i) :
    2 * limitU (i+1) = limitU i - delta i := by
  simp only [limitU, ite_eq_right (show i + 1 ≠ 1 by omega),
    ite_eq_right (show i ≠ 1 by omega), delta, u_step i hi]
  push_cast
  ring

theorem U_step (l i : ℕ) (hi : 2 ≤ i) :
    2 * U l (i+1) = U l i - delta i - c l := by
  rw [U, U, show i+1-2 = i-2+1 by omega, pow_succ, mul_inv]
  linarith [limitU_step i hi]

theorem U_last (l : ℕ) : U l (m l + 1) = 0 := by
  have hm := m_ge l
  have hq := u_scaled (m l + 1) (by omega)
  rw [show m l + 1 - 2 = m l - 1 by omega] at hq
  have he : (u (m l + 1) : ℝ) * 2 ^ (m l - 1) = 0.13559352 := by
    have h := congrArg Rat.cast (α := ℚ) (β := ℝ) hq
    norm_num at h ⊢
    exact h
  have hc : c l * (2 ^ (m l - 1) - 1) = 0.13559352 * v := by
    unfold c
    exact div_mul_cancel₀ _ (by linarith [c_denom l])
  rw [U, limitU, ite_eq_right (by omega), show m l + 1 - 2 = m l - 1 by omega]
  apply (mul_right_cancel₀ (show (2 : ℝ) ^ (m l - 1) ≠ 0 by positivity))
  rw [zero_mul]
  have ht : ((2 : ℝ) ^ (m l - 1))⁻¹ * 2 ^ (m l - 1) = 1 := inv_mul_cancel₀ (by positivity)
  linarith [congrArg (fun z => v*z) he, congrArg (fun z => z * c l) ht]

theorem U_penultimate (l : ℕ) : U l (m l) = c l := by
  have hm := m_ge l
  have hd : delta (m l) = 0 := by simp [delta, drop_tail _ (by omega : 14 ≤ m l)]
  linarith [U_step l (m l) (by omega), U_last l]

theorem U_close (l i : ℕ) : 0 ≤ limitU i - U l i ∧ limitU i - U l i ≤ c l := by
  have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i - 2)
  have h1 := inv_le_one_of_one_le₀ h
  have h2 : 0 ≤ ((2 : ℝ)^(i-2))⁻¹ := by positivity
  unfold U
  constructor <;> nlinarith [c_pos l]

def gain (l j : ℕ) := max (U l (j+2) - U l (j+3) - 16 * c l) 0

def splitPass (l j : ℕ) : Prop := j%2 = 1 ∧ j+3 ≤ m l ∧ 0 < gain l j

instance (l : ℕ) : DecidablePred (splitPass l) := fun _ => Classical.propDecidable _

def X (l i : ℕ) := if i = 1 then 0 else (1 - 2*v) - c l - delta i
def cap (l i : ℕ) := 2 * (U l i - U l (i+1))
def W (l i : ℕ) := U l i - U l (i+2)
def V (l i : ℕ) := if i = 1 then 1 else U l i
def Wmain (l i : ℕ) := if splitPass l i then W l i - gain l i else W l i
def UF (l i : ℕ) := if splitPass l i then U l (i+2) + gain l i else U l (i+2)
def companionCap (l i : ℕ) :=
  if splitPass l (i-1) then U l (i+1) + gain l (i-1) + c l else cap l i

theorem finite_schedule (l : ℕ) :
    ExpRelations (m l) (U l) (UF l) (X l) (cap l) (companionCap l) (W l) (Wmain l) (V l)
        (1 - 2 * v) ∧
    ExpDominated (m l) (U l) (UF l) (X l) (cap l) (companionCap l) (Wmain l)
        (1 - 2 * v) (c l) := by
  refine schedule_exponents_wait (ζ := 1) (splitPass l) (U_one l) (U_two l)
    (fun i hi _ => U_step l i hi) (U_last l) delta_nonneg (c_pos l).le
    (by linarith [v_bounds.2]) le_rfl ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro j hj
  obtain ⟨ho, hm, he⟩ := hj
  exact ⟨by omega, hm, delta_even _ (by omega), he, fun h => by have := h.1; omega⟩

def loss (K l : ℕ) := (T l : ℝ) ^ (K * m l)
def slack (K l : ℕ) := (T l : ℝ) ^ ((K + 4) * m l ^ 2)

/-- Once the rounded sizes satisfy ScalesOf, both sets of numerical hypotheses
of the signed induction follow for all sufficiently large log-bases. -/
theorem routing (K : ℕ) : ∀ᶠ l : ℕ in atTop,
    ∀ (d : Passes) (r : ℝ), 0 < r →
    ScalesOf d (m l) (D l) r (slack K l)
      (X l) (cap l) (companionCap l) (W l) (Wmain l) (V l) →
    d.Relations (m l) (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ U l i)
      (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ UF l i)
      (r * (D l : ℝ) ^ (1 - 2*v)) 4 ∧
    d.Dominated (m l) (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ U l i)
      (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ UF l i) (loss K l) := by
  filter_upwards [routing_slack K, eventually_ge_atTop 1] with l hs hl
  intro d r hr hd
  have ht : (1 : ℝ) ≤ T l := by exact_mod_cast (show 1 ≤ T l by have := two_le_T l; omega)
  have hD : (1 : ℝ) < D l := by
    simp only [D, Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (by omega)
  exact relations_of_exponents hD hr (one_le_pow₀ ht) (one_le_pow₀ ht) hd
    (finite_schedule l).1 (finite_schedule l).2 hs.1 hs.2

end

end ExplicitMajority.Schedule
