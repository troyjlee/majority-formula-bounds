import ExplicitMajority.Schedule.Columns

/-!
# Applying the routing estimates to integer layouts

The scale hypotheses are proved for arbitrary arriving marks on the computed
columns. Bounds on the marks and proofs about how they are routed are separate.
-/

namespace ExplicitMajority.Schedule.Exact

open Routing Global.Scale Filter

abbrev Counts (l r : ℕ) := (i : ℕ) → Fin (columns l r i) → ℕ

def layout (K l r : ℕ) (a b f g : Counts l r) : Passes where
  col i := Fin (columns l r i)
  u := a
  w := b
  uF := f
  wF := g
  L := common K l
  K := companion K l
  W := forward l
  Wm := mainCut l
  V := returnCut l

theorem layout_scales (K l r : ℕ) (a b f g : Counts l r) :
    ScalesOf (layout K l r a b f g) (m l) (D l) r (slack K l)
      (X l) (cap l) (companionCap l) (W l) (Wmain l) (V l) := by
  have hn (i : ℕ) : (layout K l r a b f g).N i = (r : ℝ) * lanes l i := by
    change ((Fintype.card (Fin (columns l r i))) : ℝ) = _
    rw [Fintype.card_fin, columns, Nat.cast_mul]
  have hc (p : Affine) : (D l : ℝ)^p.eval * slack K l / 2 ≤
      ((dyadic l p * boost K l : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← boost_cast, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (dyadic_ge l p) (Nat.cast_nonneg _)
  have hv (i : ℕ) (hi : i < m l) : (D l : ℝ)^(V l i) / 2 ≤ (returnCut l i : ℝ) := by
    have h : V l i = U l i := by
      unfold V
      split
      · rename_i hx; rw [hx, U_one]
      · rfl
    rw [h, returnCut, ite_eq_left hi, ← width_eval]
    exact dyadic_ge _ _
  refine {
    N_le := fun i _ _ => ?_
    N_ge := fun i _ _ => ?_
    L_ge := fun i _ _ => ?_
    K_ge := fun i _ _ => ?_
    W_ge := fun i hi hm => ?_
    Wm_ge := fun i hi hm => ?_
    V_ge := fun i _ hm => hv i hm
    cuts := cuts l
    first := by simp [layout, forward]
    penult := by change forward l (m l - 1) = _; rw [forward, ite_eq_right (by omega)]; rfl
    final := by simp [layout, returnCut]
    capPos := fun i _ _ => ⟨Nat.mul_pos (dyadic_pos _ _) (boost_pos _ _),
      Nat.mul_pos (dyadic_pos _ _) (boost_pos _ _)⟩
    cutPos := fun i hi hm => ?_
  }
  · rw [hn, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lanes_bound l i).2 (Nat.cast_nonneg _)
  · rw [hn, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (lanes_bound l i).1 (Nat.cast_nonneg _)
  · rw [← cap_eval]
    exact hc _
  · rw [← second_eval]
    exact hc _
  · change _ ≤ (forward l i : ℝ)
    rw [forward, ite_eq_left ⟨hi, hm⟩, ← cut_eval]
    exact dyadic_ge _ _
  · change _ ≤ (mainCut l i : ℝ)
    rw [mainCut, ite_eq_left ⟨hi, hm⟩, ← main_eval]
    exact dyadic_ge _ _
  · change 1 ≤ mainCut l i
    rw [mainCut, ite_eq_left ⟨hi,hm⟩]
    exact dyadic_pos _ _

/-- No assumptions on the widths, caps or cutoffs are needed. -/
theorem layout_routing (K : ℕ) : ∀ᶠ l : ℕ in atTop,
    ∀ r : ℕ, 0 < r → ∀ a b f g : Counts l r,
    let d := layout K l r a b f g
    d.Relations (m l) (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ U l i)
      (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ UF l i)
      (r * (D l : ℝ) ^ (1 - 2*v)) 4 ∧
    d.Dominated (m l) (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ U l i)
      (fun i => r * (D l : ℝ) ^ (1 - 2*v) * (D l : ℝ) ^ UF l i) (loss K l) := by
  filter_upwards [routing K] with l h
  intro r hr a b f g
  exact h _ r (by exact_mod_cast hr) (layout_scales K l r a b f g)

end ExplicitMajority.Schedule.Exact
