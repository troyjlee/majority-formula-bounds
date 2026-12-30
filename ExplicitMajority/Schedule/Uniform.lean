import ExplicitMajority.Schedule.Perturbation

/-!
# Interior ordinals and uniform finite common-pass prices

The endpoint comparisons control every intermediate ordinal in each listed
range. The separate common-pass bound holds at every pass of the finite
schedule and uses the geometric tail beyond receiver 15.
-/

namespace ExplicitMajority.Schedule

open Global.Scale

def priceLines := prefixPrices.flatMap fun p => [p.a,p.b,p.c]

set_option maxHeartbeats 800000 in
theorem strict_margin :
    priceLines.all (fun x => decide (x.upper < -0.0000028205)) = true := by decide +kernel

theorem margin_bound {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 15) {p : Batch} (hp : p ∈ prices i)
    {x : Line} (hx : x ∈ [p.a,p.b,p.c]) : x.value < -0.0000028205 := by
  have hm : p ∈ prefixPrices := List.mem_flatMap.mpr ⟨i, receiver_mem hi hj, hp⟩
  have ht : x ∈ priceLines := List.mem_flatMap.mpr ⟨p,hm,hx⟩
  have hq : x.upper < -0.0000028205 := of_decide_eq_true (List.all_eq_true.mp strict_margin x ht)
  have hr := Rat.cast_lt (K := ℝ) |>.mpr hq
  norm_num at hr
  linarith [x.value_le_upper]

theorem beta_slope {b : ℚ} (hb : b ∈ [beta2,beta4,beta64]) : 2*γ ≤ (b:ℝ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl|rfl|rfl <;> norm_num [beta2,beta4,beta64] <;> linarith [gamma_bounds.2]

/-- Prices are measured relative to the pre-copy ceiling, in units of v. -/
theorem ordinal_bound {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 15)
    {f : Family} {base : Line} {lo high noise β ω gain : ℚ}
    (hb : β ∈ [beta2,beta4,beta64])
    (hp : ordinals f i base lo high noise β ω gain ∈ prices i)
    {x : ℝ} (hl : lo ≤ x) (hh : x ≤ high) :
    base.value + (2*γ-β)*x + β*((noise:ℝ)-cut i) - γ*drop i < -0.0000028205 ∧
    base.value + γ*x + ω*((noise:ℝ)-cut i-gain-drop i) < -0.0000028205 ∧
    base.value + γ*x < -0.0000028205 := by
  let p := ordinals f i base lo high noise β ω gain
  have ha := margin_bound hi hj hp (x := p.a) (by simp [p])
  have ht := margin_bound hi hj hp (x := p.b) (by simp [p])
  have hc := margin_bound hi hj hp (x := p.c) (by simp [p])
  simp only [p, ordinals, Line.value_add, Line.value_timesGamma, Line.value_flat] at ha ht hc
  push_cast at ha ht
  have hx := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr (beta_slope hb))
  have hy := mul_le_mul_of_nonneg_left hh (show 0 ≤ γ by linarith [gamma_bounds.1])
  constructor
  · linarith
  constructor <;> linarith

theorem full_nonpos {i : ℕ} (hi : 2 ≤ i) : (full i).value ≤ 0 := by
  by_cases ht : 14 ≤ i
  · rw [full_tail i ht]
    apply mul_nonpos_of_nonpos_of_nonneg
    · unfold coeff
      split <;> linarith [gamma_bounds.1]
    · exact_mod_cast (u_tail i ht).1.le
  have hf : receivers.all (fun j => decide ((full j).upper ≤ 0)) = true := by decide +kernel
  have he : (full i).upper ≤ 0 := of_decide_eq_true
    (List.all_eq_true.mp hf i (receiver_mem hi (by omega)))
  exact (full i).value_le_upper.trans (by exact_mod_cast he)

theorem pass_ceiling (l i : ℕ) (hi : 1 ≤ i) (hm : i ≤ m l) :
    P l i + γ * cap l i ≤ preCopy + 32 * (m l : ℝ) * c l := by
  by_cases he : i = 1
  · subst i
    rw [P, cap, U_one, U_two, preCopy]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m l)) (c_pos l).le]
  have h := abs_le.mp (full_close l i (by omega) hm)
  linarith [mul_nonpos_of_nonneg_of_nonpos v_pos.le (full_nonpos (i := i) (by omega))]

end ExplicitMajority.Schedule
