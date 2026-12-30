import ExplicitMajority.Schedule.Rounding

/-!
# Integer column counts

Each contracted pass divides the same uncontracted width by an exact power of
two. This preserves the common lane indexing, including when a power is one.
-/

namespace ExplicitMajority.Schedule.Exact

open Global.Scale

def lanes (l i : ℕ) := if i = 1 then 1 else 2 ^ (bits l (baseExp l) - bits l (shrinkExp i))

theorem shrink_le (l i : ℕ) : (shrinkExp i).eval ≤ (baseExp l).eval := by
  have hd : drop i ≤ 1 := by unfold drop; split <;> norm_num
  have h' : (drop i : ℝ) ≤ 1 := by exact_mod_cast hd
  have hv := mul_le_mul_of_nonneg_left h' v_pos.le
  have hc : c l ≤ 0.13559352*v := by
    rw [c]
    exact div_le_self (by have := v_pos; positivity) (c_denom _)
  rw [shrink_eval, base_eval, delta]
  linarith [v_bounds.2]

theorem lanes_mul (l i : ℕ) (hi : i ≠ 1) :
    lanes l i * dyadic l (shrinkExp i) = dyadic l (baseExp l) := by
  rw [lanes, ite_eq_right hi, dyadic, dyadic, ← pow_add, Nat.sub_add_cancel
    (bits_mono l (shrink_le l i))]

theorem lanes_bound (l i : ℕ) :
    (D l : ℝ)^(X l i) / 2 ≤ lanes l i ∧ (lanes l i : ℝ) ≤ 2 * (D l : ℝ)^(X l i) := by
  by_cases hi : i = 1
  · simp [X, hi, lanes]; norm_num
  let F := shrinkExp i
  let Y := baseExp l
  have hf : 0 ≤ F.eval := by rw [shrink_eval]; exact delta_nonneg i
  have hy := hf.trans (shrink_le l i)
  have hp : 0 < (dyadic l F : ℝ) := by
    exact_mod_cast (dyadic_pos l F)
  have h := congrArg (Nat.cast (R := ℝ)) (lanes_mul l i hi)
  rw [Nat.cast_mul] at h
  have he : (D l : ℝ)^(X l i) * (D l : ℝ)^F.eval = (D l : ℝ)^Y.eval := by
    rw [← Real.rpow_add (by have := one_le_D l; linarith), X, ite_eq_right hi, shrink_eval,
      base_eval, sub_add_cancel]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [h]
    calc
      _ ≤ (D l : ℝ)^(X l i) / 2 * (D l : ℝ)^F.eval :=
        mul_le_mul_of_nonneg_left (dyadic_le l hf) (by positivity)
      _ = (D l : ℝ)^Y.eval / 2 := by rw [← he]; ring
      _ ≤ _ := dyadic_ge _ _
  · apply le_of_mul_le_mul_right _ hp
    rw [h]
    calc
      _ ≤ (D l : ℝ)^Y.eval := dyadic_le l hy
      _ = 2 * (D l : ℝ)^(X l i) * ((D l : ℝ)^F.eval / 2) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_ge l F) (by positivity)

/-- Exact column and rank parameters, including both terminal conventions. -/
def columns (l r i : ℕ) := r * lanes l i
def boost (K l : ℕ) := T l ^ ((K+4) * m l ^ 2)
def common (K l i : ℕ) := dyadic l (capExp l i) * boost K l
def companion (K l i : ℕ) := dyadic l (secondExp l i) * boost K l
def returnCut (l i : ℕ) := if i < m l then dyadic l (widthExp l i) else 0
def forward (l i : ℕ) :=
  if 1 ≤ i ∧ i + 2 ≤ m l then dyadic l (cutExp l i) else returnCut l i
def mainCut (l i : ℕ) := if 1 ≤ i ∧ i < m l then dyadic l (mainExp l i) else 0

theorem boost_cast (K l : ℕ) : (boost K l : ℝ) = slack K l := by
  rw [boost, Nat.cast_pow, slack]

theorem boost_pos (K l : ℕ) : 1 ≤ boost K l :=
  Nat.one_le_pow _ _ (by have := two_le_T l; omega)

theorem cuts (l i : ℕ) : mainCut l i ≤ forward l i ∧ forward l i ≤ returnCut l i := by
  have hw (hi : 1 ≤ i) (hm : i < m l) : dyadic l (cutExp l i) ≤ returnCut l i := by
    rw [returnCut, ite_eq_left hm]
    apply dyadic_mono
    rw [cut_eval, width_eval, W]
    exact sub_le_self _ ((finite_schedule l).1.nonneg (i+2) (by omega) (by omega))
  have hl : dyadic l (mainExp l i) ≤ dyadic l (cutExp l i) := by
    apply dyadic_mono
    rw [main_eval, cut_eval, Wmain]
    split
    · exact sub_le_self _ (le_max_right _ _)
    · exact le_rfl
  unfold forward mainCut
  split
  · rename_i h
    split
    · exact ⟨hl, hw h.1 (by omega)⟩
    · exact ⟨hl.trans (hw h.1 h.2), le_rfl⟩
  · rename_i h
    rw [ite_eq_right (by omega)]
    exact ⟨Nat.zero_le _, le_rfl⟩

end ExplicitMajority.Schedule.Exact
