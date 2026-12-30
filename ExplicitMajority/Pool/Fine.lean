import ExplicitMajority.Pool.Lanes

/-!
# A variance bound for all fine columns at once
-/

namespace ExplicitMajority.Pool

open Finset Routing Mixer

variable {z η s : ℕ}

theorem change_center {y : Fin z → ℕ} {m : ℕ} (hs : ∑ j, y j = m) (q : ℝ) :
    (∑ j, ((y j:ℝ) - q)^2) =
      variation y m + z * ((m:ℝ)/z - q)^2 := by
  have he : (∑ j, (y j:ℝ)) = m := by exact_mod_cast hs
  rw [sum_sq_sub_const (fun j => (y j:ℝ)), Fintype.card_fin, he]
  rfl

theorem center_cost {q m : ℕ} (hz : 0 < z) (h : q ≤ m ∧ m ≤ q + z) :
    (z:ℝ) * ((m:ℝ)/z - (q:ℝ)/z)^2 ≤ m := by
  have hz' : (0:ℝ) < z := by positivity
  have hl : (q:ℝ) ≤ m := by exact_mod_cast h.1
  have hu : (m:ℝ) ≤ (q:ℝ) + z := by exact_mod_cast h.2
  rw [← sub_div, div_pow, ← mul_div_assoc, sq (z:ℝ), mul_div_mul_left _ _ hz'.ne',
    div_le_iff₀ hz']
  exact (mul_le_mul (by simp : (m:ℝ) - q ≤ m) (by linarith : (m:ℝ) - q ≤ z)
    (sub_nonneg.mpr hl) (by positivity)) |>.trans_eq' (sq _).symm

variable (σ σ' : Global.Reader.Graph z) (a : Fin z → ℕ)

theorem sum_lane (e : Fin (2^η)) :
    (∑ k : Fin z, fine (twoResPerm σ σ' η s) (2^η) a (finProdFinEquiv (k,e))) =
      laneMass (2^η) a e := by
  simp only [fine, Equiv.symm_apply_apply, laneCount_eq σ σ' e.isLt]
  rw [Equiv.sum_comp (rowPerm σ η e.val).symm, sum_mixCount]
  rfl

theorem fine_variance (hz : 0 < z) (hs : Spectral σ') (ha : ∀ j, a j ≤ 2^(η+s)) :
    variation (fine (twoResPerm σ σ' η s) (2^η) a) (∑ j, a j) ≤
      (144 * ((s:ℝ)+1)^5 + 1) * (∑ j, a j : ℕ) := by
  let H := 2^η
  let π := twoResPerm σ σ' η s
  let Y := fine π H a
  let q := ∑ j, a j/H
  have hy : ∑ j, Y j = ∑ j, a j := sum_fine π (Nat.two_pow_pos η) a
  have hm : ∑ e : Fin H, laneMass H a e = ∑ j, a j := by
    rw [← hy, ← finProdFinEquiv.sum_comp Y, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun e _ => (sum_lane (s := s) σ σ' a e).symm
  have hv (e : Fin H) :
      (∑ k, ((Y (finProdFinEquiv (k,e)):ℝ) - (q:ℝ)/z)^2) ≤
        (144 * ((s:ℝ)+1)^5 + 1) * (laneMass H a e:ℝ) := by
    rw [change_center (y := fun k => Y (finProdFinEquiv (k,e))) (sum_lane σ σ' a e),
      add_mul, one_mul]
    refine add_le_add ?_ (center_cost hz (lane_bounds a e))
    have hb := twoRes_lane σ σ' hs (η := η) (s' := s) (b := 0) le_rfl e.isLt
      (fun _ => 0) a (.inl fun _ _ => rfl) ha
    simp only [variation, Y, fine, Equiv.symm_apply_apply]
    exact hb
  refine (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤
    ((z*H:ℕ):ℝ) * (((∑ j, a j : ℕ):ℝ)/(z*H:ℕ) - (q:ℝ)/z)^2)).trans ?_
  rw [← change_center hy, ← finProdFinEquiv.sum_comp (fun j => ((Y j:ℝ) - (q:ℝ)/z)^2),
    Fintype.sum_prod_type, sum_comm]
  refine (sum_le_sum fun e _ => hv e).trans_eq ?_
  rw [← mul_sum, ← Nat.cast_sum, hm]

end ExplicitMajority.Pool
