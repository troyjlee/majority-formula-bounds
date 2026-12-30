import ExplicitMajority.Pool.Exponent
import ExplicitMajority.Pool.Opening

/-!
# First comparison and center cap costs in the same exponent units

The direct signed comparison and the center cap tree have separate
prices. Both use the original raw columns, so the two prices add.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Side Filter Finset Schedule.Exact

variable {α : Type} {l r t : ℕ}

def centerForest (G : Graphs) (L : Layer (Formula α) r) (b : Bool) (c : α → ℕ)
    (l : ℕ) (k : Fin r) :=
  let x := L.column (Mixer.rowPerm (G r) (Nat.clog 2 (P₀ l))) (.const b) k
  forest b (Side.K l) (balancedTree (P₀ l) (Nat.two_pow_pos _))
    (fun i => sample x (.const b) i) c

theorem center_cost_exponent {ε : ℝ} (he : 0 < ε) : ∀ᶠ l : ℕ in atTop,
    ∀ {α : Type} {r : ℕ} (G : Graphs) (L : Layer (Formula α) r) (b : Bool) (c : α → ℕ),
    (∑ k, ((value (Formula.charge c) (centerForest G L b c l k):ℕ):ℝ)) ≤
      (D l:ℝ)^(preCopy+ε) * (L.cost (Formula.charge c):ℕ) := by
  obtain ⟨C,hC,h⟩ := forest_bound
  filter_upwards [price_exponent C he, eventually_ge_atTop 4096] with l hp hl
  intro α r G L b c
  have hh : P₀ l ≤ 2^(6*l) := by
    have ht := (sizes hl).2.2.2
    have ht' := ht.1.trans ht.2
    rw [← pow_mul] at ht'
    exact ht'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let π := Mixer.rowPerm (G r) (Nat.clog 2 (P₀ l))
  let σ := fun k => sample (n := P₀ l) (L.column π (.const b) k) (.const b)
  have hq : 0 < P₀ l := Nat.two_pow_pos _
  have hcost (k : Fin r) :
      ((value (Formula.charge c) (centerForest G L b c l k):ℕ):ℝ) ≤
        (D l:ℝ)^(preCopy+ε) * (value (Formula.charge c) (L.column π (.const b) k):ℕ) := by
    have hb := h (Side.K l) b (balancedTree (P₀ l) hq) (σ k) c
      (height_balancedTree_le hq hh) (by rw [slots_balancedTree, List.length_finRange]; exact hh)
    refine hb.trans (mul_le_mul hp ?_ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    apply Nat.cast_le.mpr
    rw [value, sum_slots_balancedTree]
    exact sample_le (Formula.charge c) _ (.const b) rfl _
  refine (sum_le_sum fun k _ => hcost k).trans_eq ?_
  rw [← mul_sum, ← Nat.cast_sum, L.column_cost _ _ _ rfl]

set_option maxHeartbeats 550000 in
theorem opening_cost_exponent (k : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ l : ℕ in atTop,
    ∀ {α : Type} {r t : ℕ} (G : Graphs) (W V : Columns l r t α) (c : α → ℕ),
    (∑ j, ∑ i, (((opening k G W V c j i).charge c:ℕ):ℝ)) ≤
      (D l:ℝ)^(preCopy+ε) * ((W.cost (Formula.charge c) + V.cost (Formula.charge c):ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := gate_charge
  filter_upwards [price_exponent (C*49) he, common_fits k, eventually_ge_atTop 4096]
    with l hp hk hl
  intro α r t G W V c
  unfold opening
  rw [(firstCol l r).sum_comp (fun j =>
    ∑ i, (((gate G W V c (common k l 1) j i).charge c:ℕ):ℝ))]
  refine (h G W V c (common k l 1)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hh : maxHeight l t ≤ 2^(6*l) := by
    have ht := maxHeight_le hl t
    rw [← pow_mul, mul_comm l] at ht
    exact ht
  have hq : 0 < maxHeight l t :=
    lt_of_lt_of_le (show 0 < P₀ l from Nat.two_pow_pos _) (Nat.le_add_right _ _)
  have hg : 0 < γ := by linarith only [Valiant.gamma_sub_two_pos]
  have hK : 0 ≤ (Side.K l:ℝ)^γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : (1:ℝ) ≤ T l := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_T l)
  calc
    _ ≤ C * (Side.K l:ℝ)^γ * (7*(T l:ℝ))^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hk) hg.le) hC.le) (log_bound hq hh) (sq_nonneg _) (mul_nonneg hC.le hK)
    _ = C*49 * (Side.K l:ℝ)^γ * (T l:ℝ)^2 := by ring
    _ ≤ C*49 * (Side.K l:ℝ)^γ * (T l:ℝ)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (mul_nonneg (by positivity) hK)
    _ ≤ _ := hp

end ExplicitMajority.Pool
