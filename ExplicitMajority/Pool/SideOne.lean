import ExplicitMajority.Pool.Cutoff

/-!
# Marks sent from the first comparison to side level one

The unsigned excess and the signed ranks above Z together consume at
most T⁻ᵃ of the next mark budget, for each fixed a. The estimate includes
both signs and all Bd copies.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Round Side Routing Schedule.Exact Filter

variable {l r t j K : ℕ}

theorem first_tail (d : Passes) (hl : 4096 ≤ l) (hr : 0 < r) (hn : d.N 1 = r)
    (hc : d.L 1 = common K l 1) (hk : 1 ≤ d.K 1)
    (hf : d.FirstPass (scale l r) (E l r) 4 (2*(T l:ℝ)^(j+12)) 2) :
    (d.excess 1 + d.surv 1 (Z l)) * Z l ≤ 8 * (T l:ℝ)^(j+12) * (r*A l:ℕ) := by
  have hL : 1 ≤ d.L 1 := hc.symm ▸ Nat.mul_pos (dyadic_pos _ _) (boost_pos _ _)
  have hN : 0 < d.N 1 := by rw [hn]; positivity
  have ha : scale l r 1 ≤ 2*((r*A l:ℕ):ℝ) := by
    rw [scale, Schedule.U_one, Real.rpow_one]
    exact A_floor l r
  have hc' : (16:ℝ)*A l ≤ d.L 1 := by rw [hc]; exact_mod_cast cap_large K l
  have hm : 2*d.mass 1 ≤ d.N 1 * d.L 1 := by
    rw [hn]
    rw [Nat.cast_mul] at ha
    linarith only [ha, hf.mass, mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) r)]
  obtain ⟨_,_,hex,_,ht⟩ := d.pass_bounds 1 hN hL hk hm (by rw [hf.comp, mul_zero]; positivity)
  have hz : 2*(|d.signed 1| + d.cmass 1) ≤ d.N 1 * Z l := by
    have he : E l r ≤ (r:ℝ)*D l := by
      unfold E
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_D l)
        (show 1-2*v ≤ 1 by linarith [v_bounds.1])
    have hd : (4:ℝ)*D l ≤ Z l := by exact_mod_cast drift_cut hl
    rw [hf.comp, hn]
    linarith only [hf.drift, he, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) r)]
  have hs := ht _ (Z_pos l) hz
  rw [d.cvar_eq_zero hf.comp, add_zero, le_div_iff₀ (by exact_mod_cast Z_pos l)] at hs
  rw [d.cvar_eq_zero hf.comp, zero_div, add_zero,
    le_div_iff₀ (by have : (0:ℝ) < d.L 1 := by exact_mod_cast hL
                    positivity)] at hex
  have hx : (Z l:ℝ) ≤ 2*d.L 1 := by
    have : (Z l:ℝ) ≤ A l := by exact_mod_cast Z_le_A hl
    linarith [Nat.cast_nonneg (α := ℝ) (A l)]
  have he := (mul_le_mul_of_nonneg_left hx (by unfold Passes.excess; positivity :
    0 ≤ d.excess 1)).trans hex
  have hv := hf.var.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  linarith only [he,hs,hv]

theorem pay_side_one (a j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ (r : ℕ) (x : ℝ),
    x * Z l ≤ 8 * (T l:ℝ)^(j+12) * (r*A l:ℕ) →
    (T l:ℝ)^a * (2^l*copies l:ℕ) * x * (U l * H l:ℕ) ≤ ((copies l*r)*A l:ℕ) := by
  filter_upwards [H_reserve (a+(j+12)+3)] with l hl
  intro r x hx
  have ht : (2:ℝ) ≤ T l := by exact_mod_cast two_le_T l
  have hh : (T l:ℝ)^a * T l^(j+12) * 8 ≤ H l := by
    have hp : (T l:ℝ)^(a+(j+12)+3) ≤ H l := by exact_mod_cast hl
    rw [pow_add, pow_add] at hp
    rw [show (8:ℝ) = 2^3 by norm_num]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 3)
      (by positivity)) hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < H l by unfold H; positivity)
  have h := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (T l:ℝ)^a * copies l)
  have h' := mul_le_mul_of_nonneg_left hh (by positivity :
    (0:ℝ) ≤ (copies l:ℝ) * ((r*A l:ℕ):ℝ))
  unfold Z at h
  push_cast at h h' ⊢
  linarith only [h,h']

theorem side_one (a j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r t : ℕ},
    0 < r → ∀ (G : Graphs), Good G → ∀ (P Q : Inputs l r t) (u w f g : Counts l r)
    (y : Fin (size l r t) → Bool),
    P.Valid (T l^j) false y → Q.Valid (T l^j) true y → SideBounds y →
    |signedDiff (high l r t) y| ≤ r → ∀ K : ℕ,
    let d := passes K G P Q u w f g
    (T l:ℝ)^a * (2^l*copies l:ℕ) * (d.excess 1 + d.surv 1 (Z l)) * (U l * H l:ℕ) ≤
      ((copies l*r)*A l:ℕ) := by
  filter_upwards [pay_side_one a j, eventually_ge_atTop 4096] with l hp hl
  intro r t hr G hg P Q u w f g y hP hQ hs hd K d
  apply hp
  apply first_tail (K := K) d hl hr _ rfl _ (firstPass K G P Q u w f g hl hr hg hP hQ hs hd)
  · change (Fintype.card (Fin (columns l r 1)):ℝ) = _
    simp [columns, lanes]
  · exact Nat.mul_pos (dyadic_pos _ _) (boost_pos _ _)

end ExplicitMajority.Pool
