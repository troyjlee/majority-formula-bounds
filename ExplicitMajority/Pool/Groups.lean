import ExplicitMajority.Pool.Fine
import ExplicitMajority.Side.Levels

/-!
# Grouping the intermediate columns

The same row permutation gives both the fine counts and the grouped counts.
At near levels the number f of intermediate columns in a group fits inside
the factor U H^i in the side budget.
-/

namespace ExplicitMajority.Pool

open Finset Routing Mixer

variable {r z f s η : ℕ} {ι : Type} [Fintype ι]

def group (u : Fin r × Fin f ≃ Fin z) (y : Fin z → ℕ) (k : Fin r) :=
  ∑ j, y (u (k,j))

theorem group_sum (u : Fin r × Fin f ≃ Fin z) (y : Fin z → ℕ) :
    ∑ k, group u y k = ∑ j, y j := by
  rw [← u.sum_comp y, Fintype.sum_prod_type]
  rfl

theorem group_variance (u : Fin r × Fin f ≃ Fin z) (hf : 0 < f) (y : Fin z → ℕ) (m : ℕ) :
    variation (group u y) m ≤ f * variation y m := by
  have hz : z = r*f := by simpa using (Fintype.card_congr u).symm
  have he : (m:ℝ) / r = f * ((m:ℝ)/z) := by
    rw [hz, Nat.cast_mul, ← div_div, mul_div_cancel₀ _ (by positivity : (f:ℝ) ≠ 0)]
  let d := fun k => (y k:ℝ) - (m:ℝ)/z
  have h (k : Fin r) : (group u y k:ℝ) - (m:ℝ)/r = ∑ j, d (u (k,j)) := by
    simp [group, d, sum_sub_distrib, he]
  unfold variation
  rw [← u.sum_comp (fun k => ((y k:ℝ) - (m:ℝ)/z)^2), Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro k _
  rw [h]
  simpa only [card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => d (u (k,j))))

/-- Split the side width multiplier 2^b into f groups per baseline
and 2^η lanes per intermediate column, using the copy exponent c. -/
def factor (b c : ℕ) : ℕ := 2^(b-c)

theorem split_width (r b c : ℕ) : (r*factor b c) * 2^(min b c) = r*2^b := by
  rw [factor, mul_assoc, ← pow_add, Nat.sub_add_min_cancel]

theorem split_max (r b c : ℕ) : r * factor b c = max r (r*2^b / 2^c) := by
  rcases le_total b c with h|h
  · rw [factor, Nat.sub_eq_zero_of_le h, pow_zero, mul_one, max_eq_left]
    exact Nat.div_le_of_le_mul (by
      rw [mul_comm (2^c)]
      exact Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  · have he := split_width r b c
    rw [min_eq_right h] at he
    rw [← he, Nat.mul_div_cancel _ (Nat.two_pow_pos _), max_eq_right]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem near_factor {l i : ℕ} (hl : 4096 ≤ l) (hi : i ≤ Side.depth l) (c : ℕ) :
    factor (Side.widthBits l i) c ≤ Side.U l * Side.H l^i := by
  have hx := Side.indices hl
  have hd : i/Side.block l ≤ 1 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < Side.block l)]
    omega
  rw [factor, Side.U, Side.H, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Side.widthBits
  have := Nat.mul_le_mul_left (Side.extra l) hd
  omega

variable (X : ι → Profile z)

def fineCounts (π : ℕ → Equiv.Perm (Fin z)) (H : ℕ) (j : Fin (z*H)) :=
  ∑ i, ∑ b, fine π H ((X i).shape.lengthAt ((X i).a b)) j

theorem recover (π : ℕ → Equiv.Perm (Fin z)) {H : ℕ} (hH : 0 < H) (k : Fin z) :
    (∑ e : Fin H, fineCounts X π H (finProdFinEquiv (k,e))) = count X π k := by
  unfold fineCounts count Profile.count
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_lanes π hH _ k

theorem charge_of_fit (ht : ∀ i, (X i).shape.lists ≤ z) (hz : 0 < z) :
    charge X = marks X := by
  apply sum_congr rfl
  intro i _
  apply Nat.eq_of_mul_eq_mul_left hz
  rw [Profile.charge_eq, max_eq_left (ht i)]

variable (σ σ' : Global.Reader.Graph z)

theorem intermediate (hs : Spectral σ) (hs' : Spectral σ')
    (hh : ∀ i, (X i).shape.rows ≤ 2^(η+s)) :
    variation (count X (twoResPerm σ σ' η s)) (marks X) ≤
      Fintype.card ι * (5184 * (((η+s:ℕ):ℝ)+1)^7) * charge X := by
  let π := twoResPerm σ σ' η s
  refine combine X (fun i => (X i).count π) fun i =>
    (X i).combine (fun b => (X i).shape.count π ((X i).a b)) fun b => ?_
  have hv := twoRes_intermediate σ σ' hs hs' (η := η) (s' := s) (b := 0) le_rfl
    (fun _ => 0) ((X i).shape.lengthAt ((X i).a b)) (.inl fun _ _ => rfl)
    (fun j => ((X i).shape.length_le ((X i).bound b) j).trans (hh i))
  rw [(X i).shape.sum_length _ ((X i).bound b)] at hv
  exact hv

theorem fine_all (hz : 0 < z) (hs' : Spectral σ')
    (hh : ∀ i, (X i).shape.rows ≤ 2^(η+s)) :
    variation (fineCounts X (twoResPerm σ σ' η s) (2^η)) (marks X) ≤
      Fintype.card ι * (144 * ((s:ℝ)+1)^5 + 1) * charge X := by
  let y := fun i b => fine (twoResPerm σ σ' η s) (2^η) ((X i).shape.lengthAt ((X i).a b))
  refine combine X (fun i k => ∑ b, y i b k) fun i => (X i).combine (y i) fun b => ?_
  have hv := fine_variance σ σ' ((X i).shape.lengthAt ((X i).a b)) hz hs'
    (η := η) (s := s) (fun j => ((X i).shape.length_le ((X i).bound b) j).trans (hh i))
  rw [(X i).shape.sum_length _ ((X i).bound b)] at hv
  exact hv

end ExplicitMajority.Pool
