import GeneralMajority.Rates

/-! # Range of rates and logarithmic gain

Writing x = 1/q, there are fewer than x^(80m+120) earlier rates.
Two extra powers of x suffice to dominate the logarithm of the
largest cut size. -/

namespace Strong
open Majority Majority.SmallFormulas Filter Real
noncomputable section

def power (m : ℕ) := 80*m+122

theorem choose_power {c : ℝ} (hc : 0 < c) (hc' : c < 1/80) :
    ∃ m : ℕ, 0 < m ∧ (power m:ℝ)*c ≤ m := by
  have h : 0 < 1-80*c := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (122*c/(1-80*c))
  have h0 : (0:ℝ) < m := lt_trans (by positivity) hm
  refine ⟨m,Nat.cast_pos.mp h0,?_⟩
  unfold power; push_cast
  linarith only [(div_lt_iff₀ h).mp hm]

def floorX (m : ℕ) : ℝ := 4*10^45 + 7*(10*(m:ℝ)+12) + C₀ + 2*C₁

theorem floorX_one (m : ℕ) : 1 ≤ floorX m := by
  unfold floorX
  linarith [Nat.cast_nonneg (α := ℝ) m,one_le_C₀,C₁_pos]

def atRoot {m : ℕ} (hm : 0 < m) (x : ℝ) (hx : floorX m ≤ x) : Scale m :=
  have one := (floorX_one m).trans hx
  have x0 := one_pos.trans_le one
  have q1 := (inv_le_one₀ x0).mpr one
  have qi := pow_le_of_le_one (inv_nonneg.mpr x0.le) q1 hm.ne'
  have spread : ∀ u : ℝ, 0 ≤ u → u ≤ x → u*x⁻¹^m ≤ 1 := fun u hu hub =>
    (mul_le_mul_of_nonneg_left qi hu).trans (by rw [← div_eq_mul_inv]; exact (div_le_one x0).mpr hub)
  { q := x⁻¹
    pos := inv_pos.mpr x0
    le := q1
    small := spread C₀ (zero_le_one.trans one_le_C₀) (by
      unfold floorX at hx; linarith [Nat.cast_nonneg (α := ℝ) m,C₁_pos])
    tiny := spread (2*C₁) (mul_pos two_pos C₁_pos).le (by
      unfold floorX at hx; linarith [Nat.cast_nonneg (α := ℝ) m,one_le_C₀]) }

/-- A bound on the log of the scale at the last rate. -/
theorem log_bound {m j : ℕ} {x : ℝ} (hx : floorX m ≤ x) (hj : (j:ℝ) < x^(80*m+120)) :
    log (4*10^45 * (x^(10*m+12))^(4*j+3)) ≤ x^power m := by
  have hx1 := (floorX_one m).trans hx
  have hx0 := one_pos.trans_le hx1
  let K := x^(80*m+120)
  have hk : 1 ≤ K := one_le_pow₀ hx1
  have hj' : 4*(j:ℝ)+3 ≤ 7*K := by change _ < K at hj; linarith
  have hA : 4*10^45 + 7*(10*(m:ℝ)+12) ≤ x := by
    unfold floorX at hx; linarith [one_le_C₀,C₁_pos]
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  have lhs : log (4*10^45) ≤ 4*10^45*(K*x) :=
    (log_le_sub_one_of_pos (by norm_num)).trans
      ((sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hk hx1)))
  have rhs : (4*(j:ℝ)+3)*((10*(m:ℝ)+12)*log x) ≤ 7*K*((10*(m:ℝ)+12)*x) :=
    mul_le_mul hj' (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hx0).trans
      (sub_le_self _ zero_le_one)) (by positivity)) (mul_nonneg (by positivity) (log_nonneg hx1)) (by linarith)
  refine (add_le_add lhs rhs).trans ?_
  have eq : x^power m = x*(K*x) := by
    rw [show power m = (80*m+120)+2 by unfold power; omega,pow_add]
    unfold K; ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ K*x by positivity)]

theorem Scale.cut_le {m j : ℕ} {x n : ℝ} (P : Scale m) (e : P.q = x⁻¹)
    (hx : floorX m ≤ x) (hn : 0 < n) (h : log n = x^power m) (hj : (j:ℝ) < P.count) :
    4*10^45*P.l₂ (P.rate j) ≤ n := by
  have hx0 := one_pos.trans_le ((floorX_one m).trans hx)
  have hg := P.γ_pos
  have hp := P.rate_pos j
  rw [P.count_eq,e,inv_pow,one_div,inv_inv] at hj
  have last := (log_le_log_iff (by positivity) hn).mp ((log_bound hx hj).trans_eq h.symm)
  apply le_trans _ last
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have w : P.W ≤ 1/P.γ := (le_div_iff₀ hg).mpr P.Wγ
  refine (div_le_div_of_nonneg_right w (sq_nonneg (P.rate j))).trans_eq ?_
  rw [rate,P.γ_pow,e,inv_pow,one_div,inv_inv,inv_pow,inv_pow,div_inv_eq_mul,← pow_mul]
  conv_lhs => lhs; rw [← pow_one (x^(10*m+12))]
  rw [← pow_add]
  congr 1 <;> omega

theorem eventually_scale {c : ℝ} {m : ℕ} (hm : 0 < m) (hc : (power m:ℝ)*c ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Scale m,
      P.a * (log n)^c ≤ 1 ∧ ∀ j : ℕ, (j:ℝ) < P.count → 4*10^45*P.l₂ (P.rate j) ≤ n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (floorX m ^ power m),eventually_ge_atTop 1] with n hn hn1
  have ne : power m ≠ 0 := by unfold power; omega
  let x := (log n)^((power m:ℝ)⁻¹)
  have hx : floorX m ≤ x := by
    have h0 := zero_le_one.trans (floorX_one m)
    have hpow := Real.rpow_le_rpow (pow_nonneg h0 _) hn (inv_nonneg.mpr (Nat.cast_nonneg (power m)))
    rwa [Real.pow_rpow_inv_natCast h0 ne] at hpow
  have hx1 := (floorX_one m).trans hx
  have en : log n = x^power m := (Real.rpow_inv_natCast_pow (log_natCast_nonneg _) ne).symm
  let P := atRoot hm x hx
  have eq : P.q = x⁻¹ := rfl
  refine ⟨P,?_,fun j hj => P.cut_le eq hx (by positivity) en hj⟩
  rw [Scale.a,eq,inv_pow,en,← Real.rpow_natCast_mul (zero_le_one.trans hx1),inv_mul_le_iff₀ (by positivity),mul_one]
  exact (Real.rpow_le_rpow_of_exponent_le hx1 hc).trans_eq (Real.rpow_natCast x m)

end
end Strong
