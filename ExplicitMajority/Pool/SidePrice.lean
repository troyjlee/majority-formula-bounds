import ExplicitMajority.Pool.Forest

/-!
# Actual charges of the full side forests

Every node contributes all 2K raw cap gates. Both the direct and dual
versions have the same charge, including the common cost-based rotations.
-/

namespace ExplicitMajority.Pool

open Finset Global.Scale Formula SlotTree Side

variable {α β : Type} {l r i : ℕ}

def forest (b : Bool) (K : ℕ) (t : SlotTree β) (σ : β → Formula α) (c : α → ℕ) :=
  let w := fun i => (σ i).charge c
  (if b then capTreeHigh K w t else capTree K w t).map (Formula.subst σ)

theorem forest_cost (b : Bool) (K : ℕ) (t : SlotTree β) (σ : β → Formula α) (c : α → ℕ) :
    value (Formula.charge c) (forest b K t σ c) =
      let w := fun i => (σ i).charge c
      value (Formula.charge w) (capTree K w t) := by
  cases b <;> simp only [value, forest, List.map_map, Function.comp_def, charge_subst,
    Bool.false_eq_true, ite_false, ite_true]
  exact charge_capTreeHigh _ _ _

theorem log_bound {n : ℕ} (hn : 0 < n) (hh : n ≤ 2^(6*l)) :
    Real.log (2*(n:ℝ))^2 ≤ (7*(T l:ℝ))^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (l:ℝ)+2 ≤ T l := by exact_mod_cast base_le l
  apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
  calc
    _ ≤ Real.log ((2:ℝ)^(6*l+1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num)
    _ = ((6*l+1:ℕ):ℝ)*Real.log 2 := Real.log_pow _ _
    _ ≤ ((6*l+1:ℕ):ℝ)*1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := by push_cast; linarith

theorem forest_bound : ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} {l : ℕ} (K : ℕ) (b : Bool)
    (t : SlotTree β) (σ : β → Formula α) (c : α → ℕ),
    t.height ≤ 6*l → t.slots.length ≤ 2^(6*l) →
    ((value (Formula.charge c) (forest b K t σ c):ℕ):ℝ) ≤
      C * (K:ℝ)^γ * (T l:ℝ)^3 * (value (fun i => (σ i).charge c) t.slots:ℕ) := by
  obtain ⟨C,hC,h⟩ := charge_capTree_le
  refine ⟨C*6*7^2, by positivity, ?_⟩
  intro α β l K b t σ c ht hs
  rw [forest_cost]
  let w : β → ℕ := fun i => (σ i).charge c
  refine (h K w t).trans ?_
  have hh : (t.height:ℝ) ≤ 6*(T l:ℝ) := by
    have h' := ht.trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right l 2) (base_le l)))
    exact_mod_cast h'
  have hk : 0 ≤ (K:ℝ)^γ := Real.rpow_nonneg (by positivity) _
  have hv := log_bound t.length_slots_pos hs
  calc
    _ ≤ C * (K:ℝ)^γ * (6*(T l:ℝ)) * (7*(T l:ℝ))^2 * value w t.slots := by
      unfold value
      gcongr
    _ = _ := by unfold w; ring

def sideForest (G : Graphs) (L : Layer (Formula α) (width l r i)) (b : Bool) (c : α → ℕ)
    (k : Fin (r*S l (bottom l i))) :=
  forest b (K l) (sideTree l i)
    (fun v => sideWire G L (.const b) (partitionCols l r i (k,v.1)) v.2) c

theorem side_price : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} {l r i : ℕ},
    4096 ≤ l → ∀ (G : Graphs) (L : Layer (Formula α) (width l r i)) (b : Bool) (c : α → ℕ),
    (∑ k, ((value (Formula.charge c) (sideForest G L b c k):ℕ):ℝ)) ≤
      C * (K l:ℝ)^γ * (T l:ℝ)^3 * (L.cost (Formula.charge c):ℕ) := by
  obtain ⟨C,hC,h⟩ := forest_bound
  refine ⟨C,hC,?_⟩
  intro α l r i hl G L b c
  let f := fun j t => (sideWire G L (.const b) j t).charge c
  have hp (k : Fin (r*S l (bottom l i))) :=
    h (K l) b (sideTree l i)
      (fun v => sideWire G L (.const b) (partitionCols l r i (k,v.1)) v.2) c
      (height_bound hl i) (slots_bound hl i)
  refine (sum_le_sum fun k _ => hp k).trans ?_
  rw [← mul_sum, ← Nat.cast_sum, level_sum (l := l) (i := i) (r := r) f]
  have hk : 0 ≤ (K l:ℝ)^γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (side_cost G L (.const b) (Formula.charge c) rfl)) (by positivity)

end ExplicitMajority.Pool
