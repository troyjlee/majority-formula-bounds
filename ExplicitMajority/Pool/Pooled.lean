import ExplicitMajority.Pool.Inputs

/-!
# Pooled counts

One squared deviation estimate for a center column together with all
its nearby groups. The exponent is explicit in the bound on type counts.
-/

namespace ExplicitMajority.Pool

open Side Global Global.Scale Round Finset Mixer Routing

variable {l r j t : ℕ} {b : Bool} {y : Fin (size l r t) → Bool}

theorem base_le (l : ℕ) : l+2 ≤ T l := Nat.le_pow_clog (by decide) _

theorem mixer_cost (hl : 4096 ≤ l) (j : ℕ) :
    (T l:ℝ)^j * (5184 * ((6*(l:ℝ)+1)^7)) ≤ (T l:ℝ)^(j+10) := by
  have ht : (4096:ℝ) ≤ T l := by
    exact_mod_cast hl.trans (Nat.le_trans (Nat.le_add_right _ _) (base_le l))
  have ht' : (l:ℝ)+2 ≤ T l := by exact_mod_cast base_le l
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ 5184 * (7*(T l:ℝ))^7 := by gcongr; linarith
    _ = (5184 * 7^7) * (T l:ℝ)^7 := by ring
    _ ≤ (T l:ℝ)^3 * (T l:ℝ)^7 := by
      have h := pow_le_pow_left₀ (by norm_num) ht 3
      gcongr
      exact le_trans (by norm_num : (5184:ℝ) * 7^7 ≤ 4096^3) h
    _ = _ := by ring

namespace Inputs

variable (P : Inputs l r t) (G : Graphs)

theorem center_variance (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G)
    (hp : P.Valid (T l^j) b y) :
    variation (P.centerCounts G) (∑ k, P.centerCounts G k) ≤
      (T l:ℝ)^(j+10) * (r*A l:ℕ) := by
  have hv := variance P.center.data (G _) (hg _ hr) hp.room
  rw [Fintype.card_fin] at hv
  unfold centerCounts
  rw [count_sum]
  have ht : (P.center.types:ℝ) ≤ (T l:ℝ)^j := by exact_mod_cast hp.types
  have he : Nat.clog 2 (P₀ l) ≤ 6*l := by
    apply Nat.clog_le_of_le_pow
    obtain ⟨_,_,_,h,h'⟩ := sizes hl
    rw [← pow_mul] at h'
    exact (h.trans h').trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he' : (Nat.clog 2 (P₀ l):ℝ)+1 ≤ 6*(l:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ he
  refine hv.trans (mul_le_mul ?_ (Nat.cast_le.mpr hp.budget) (by positivity) (by positivity))
  refine le_trans ?_ (mixer_cost hl j)
  have hu : (1:ℝ) ≤ 6*(l:ℝ)+1 := by simp
  gcongr
  · norm_num
  · exact (pow_le_pow_left₀ (by positivity) he' 5).trans (pow_le_pow_right₀ hu (by decide))

theorem group_variance_le (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G)
    (hp : P.Valid (T l^j) b y) (hs : SideBounds y) (i : Fin (used l t)) :
    variation (P.sideCounts G i) (∑ k, P.sideCounts G i k) ≤
      (T l:ℝ)^(j+10) * (r*A l:ℕ) := by
  let u := finProdFinEquiv (m := r) (n := mult l (i.val+1))
  have hz := width_pos (l := l) hr (i.val+1)
  have hv := intermediate (P.side i).data (G _) (G _) (hg _ hz) (hg _ hz)
    (η := laneBits l (i.val+1)) (s := 3*l) (P.side_rows hl hp i)
  rw [charge_of_fit _ (hp.lists i) hz, hp.sideMarks, Fintype.card_fin] at hv
  have hi : i.val+1 ≤ depth l := i.isLt.trans_le (min_le_right _ _)
  have hi' : i.val < levels l t := i.isLt.trans_le (min_le_left _ _)
  have hb : mult l (i.val+1) * Round.marks b y i.val ≤ r*A l := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (near_factor hl hi _)).trans (hs b _ hi')
  have ht : ((P.side i).types:ℝ) ≤ (T l:ℝ)^j := by exact_mod_cast hp.sideTypes i
  have he : laneBits l (i.val+1) + 3*l ≤ 6*l := by
    have := width_retained hl (show i.val+1 ≤ 2*depth l by omega)
    have := u_bounds l
    have := depth_bounds hl
    unfold laneBits
    omega
  have he' : ((laneBits l (i.val+1) + 3*l : ℕ):ℝ) + 1 ≤ 6*(l:ℝ)+1 := by
    exact_mod_cast Nat.succ_le_succ he
  unfold sideCounts
  rw [group_sum]
  refine (group_variance u (mult_pos l _) _ _).trans ?_
  have heq := count_sum (P.side i).data (perm G i)
  erw [heq, hp.sideMarks]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [mul_left_comm, ← Nat.cast_mul]
  refine mul_le_mul ?_ (Nat.cast_le.mpr hb) (by positivity) (by positivity)
  refine le_trans ?_ (mixer_cost hl j)
  gcongr

theorem pooled (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G)
    (hp : P.Valid (T l^j) b y) (hs : SideBounds y) :
    variation (P.total G) (∑ k, P.total G k) ≤
      (T l:ℝ)^(j+12) * (r*A l:ℕ) := by
  let I := Option (Fin (used l t))
  have hv (i : I) : variation (P.part G i) (∑ k, P.part G i k) ≤
      (T l:ℝ)^(j+10) * (r*A l:ℕ) := by
    cases i with
    | none => exact P.center_variance G hl hr hg hp
    | some i => exact P.group_variance_le G hl hr hg hp hs i
  have ht : (Fintype.card I:ℝ) ≤ T l := by
    have hd := (depth_bounds hl).2
    have he : used l t ≤ depth l := min_le_right _ _
    have hh : used l t + 1 ≤ T l := by have := base_le l; omega
    simpa [I] using (Nat.cast_le (α := ℝ)).mpr hh
  unfold total
  rw [sum_comm]
  refine (variation_sum (P.part G) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hv i) (by positivity)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ (T l:ℝ) * (T l * ((T l:ℝ)^(j+10) * (r*A l:ℕ))) := by gcongr
    _ = _ := by rw [pow_add, pow_add]; ring

end Inputs
end ExplicitMajority.Pool
