import ExplicitMajority.Init.Columns

/-!
# One row mixing suffices for the initial mark budget

The variance estimate after the first sort and shuffle is proportional to the
column height p, up to logarithms. Since p ≤ B³ and A has exponent above 7/4,
even the sum of absolute deviations fits the required budget after sorting again.
-/

namespace ExplicitMajority.Init

open Global Global.Scale Mixer Filter Finset

noncomputable def variance (p : ℕ) : ℝ := 144 * ((Nat.clog 2 (2*p) : ℝ)+1)^5

/-- Enough room for the deviations and the one-bit deficit on the lower layer. -/
theorem room : ∀ᶠ l in atTop,
    4 * variance (Side.P₀ l) * Side.P₀ l ≤ (Side.A l : ℝ)^2 ∧ 2 < Side.A l := by
  filter_upwards [eventually_ge_atTop 4096,
    loss_subpower 9 0 (show 0 < (1:ℝ)/2 by norm_num)] with l hl ht
  rw [pow_zero, mul_one] at ht
  have ht' : 4096 ≤ T l := hl.trans (by exact (Nat.le_add_right _ _).trans (Reader.le_T l))
  have hd : (2:ℝ)^l ≤ D l := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right l (root l))
  have hp : Side.P₀ l ≤ (2^l)^3 := (Side.sizes hl).2.2.2.1.trans (Side.sizes hl).2.2.2.2
  have hp' : (Side.P₀ l : ℝ) ≤ (D l:ℝ)^3 :=
    le_trans (by exact_mod_cast hp) (pow_le_pow_left₀ (by positivity) hd 3)
  have hc : Nat.clog 2 (2*Side.P₀ l) ≤ 1 + l*3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul_left _ hp
  have hc' : (Nat.clog 2 (2*Side.P₀ l) : ℝ) + 1 ≤ 4*T l := by
    exact_mod_cast (show Nat.clog 2 (2*Side.P₀ l) + 1 ≤ 4*T l by have := Reader.le_T l; omega)
  have hconst : (16:ℝ)*144*4^5 ≤ (T l:ℝ)^4 :=
    (show (16:ℝ)*144*4^5 ≤ ((4096:ℕ):ℝ)^4 by norm_num).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht') 4)
  have hvar : 16 * variance (Side.P₀ l) ≤ (D l:ℝ)^((1:ℝ)/2) := by
    apply le_trans _ ht
    calc
      _ ≤ 16 * (144 * (4*(T l:ℝ))^5) := by unfold variance; gcongr
      _ = (16*144*4^5)*(T l:ℝ)^5 := by ring
      _ ≤ (T l:ℝ)^4 * (T l:ℝ)^5 := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = _ := by ring
  have hD := one_le_D l
  have hD' : 0 < (D l:ℝ) := by linarith
  have ha : (D l:ℝ)^(2-2*v) ≤ 2*Side.A l := by
    have h := Schedule.Exact.dyadic_ge l
      (Schedule.Exact.Affine.mul 2 (Schedule.Exact.Affine.unit - Schedule.Exact.Affine.coeff 1))
    have e : (Schedule.Exact.Affine.mul 2
        (Schedule.Exact.Affine.unit - Schedule.Exact.Affine.coeff 1)).eval = 2-2*v := by
      simp; ring
    rw [e] at h
    unfold Side.A
    linarith
  constructor
  · have hv : 16 * variance (Side.P₀ l) * Side.P₀ l ≤ (2*(Side.A l:ℝ))^2 := by
      apply (mul_le_mul hvar hp' (by positivity) (by positivity)).trans
      apply le_trans _ (pow_le_pow_left₀ (by positivity) ha 2)
      rw [← Real.rpow_natCast (D l : ℝ) 3, ← Real.rpow_add hD', ← Real.rpow_mul_natCast hD'.le]
      apply Real.rpow_le_rpow_of_exponent_le hD
      push_cast
      linarith [v_bounds.2]
    linarith
  · have h8 : (8:ℝ) ≤ (2:ℝ)^l := (show (8:ℝ) ≤ 2^3 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have h1 := Real.rpow_le_rpow_of_exponent_le hD (show (1:ℝ) ≤ 2-2*v by linarith [v_bounds.2])
    rw [Real.rpow_one] at h1
    exact_mod_cast (show (2:ℝ) < Side.A l by linarith)

variable {p r : ℕ}

theorem low_le_half (σ : Reader.Graph r) (hs : Spectral σ) (x : Fin (2*(p*r)) → Bool)
    (hr : 0 < r) (hx : weight x ≤ p*r) {A : ℕ} (ha : 4 * variance p * p ≤ (A:ℝ)^2) :
    let π := rowPerm σ (Nat.clog 2 (2*p))
    2 * lowOnes (sign p r) (fun w => (sort p π w).eval x) ≤ r*A := by
  intro π
  let y := arrive p π x
  let μ := (weight x : ℝ) / r
  have hv : ∑ k, ((y k:ℝ) - μ)^2 ≤ variance p * weight x := by
    have h := mixer_band σ hs (p := 2*p) (b := 0) (fun _ => 0) (column p r x)
      (.inl fun _ _ => rfl) (fun _ => by rw [zero_add]; exact weight_le _)
    rw [column_sum] at h
    exact h
  have hx' : (weight x:ℝ) ≤ (p:ℝ)*r := by exact_mod_cast hx
  have hm : μ ≤ p := (div_le_iff₀ (by positivity)).mpr hx'
  have ht : ((∑ k, (y k - p) : ℕ) : ℝ) ≤ ∑ k, |(y k:ℝ) - μ| := by
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro k _
    by_cases hk : p ≤ y k
    · rw [Nat.cast_sub hk]
      exact (sub_le_sub_left hm _).trans (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le (not_le.mp hk).le, Nat.cast_zero]; exact abs_nonneg _
  have he := Routing.sum_abs_le_sqrt univ (fun k => (y k:ℝ) - μ)
  rw [card_univ, Fintype.card_fin] at he
  have hvp : 0 ≤ variance p := by unfold variance; positivity
  have hu : Real.sqrt ((r:ℝ) * ∑ k, ((y k:ℝ)-μ)^2) ≤ (r:ℝ)*A/2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (r:ℝ) * (variance p * ((p:ℝ)*r)) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hx' hvp)) (by positivity)
      _ = (4*variance p*p) * ((r:ℝ)^2/4) := by ring
      _ ≤ (A:ℝ)^2 * ((r:ℝ)^2/4) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by ring
  have hb := ht.trans (he.trans hu)
  rw [eval_sort, low _ (arrive_le π x)]
  exact_mod_cast (show 2*((∑ k, (y k - p) : ℕ) : ℝ) ≤ (r:ℝ)*A by linarith)

end ExplicitMajority.Init
