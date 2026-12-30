import ExplicitMajority.Side.Readout

/-!
# Polynomial bounds for the largest side level and for all slots

The number of side columns includes both the growth of the baseline count
and the growth of the side width. The bounds apply at every intermediate round.
-/

namespace ExplicitMajority.Side

open Global Global.Scale Schedule.Exact Filter

theorem width_power {l : ℕ} (hl : 4096 ≤ l) (t : ℕ) :
    S l (block l*t) ≤ ((2^l)^2)^t := by
  have hq : 4*Q l ≤ 2^l := by
    rw [Q, show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (by have := (depth_bounds hl).2; have := q_le l; omega)
  rw [width_final hl, sq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hq) _

def baselines (n t : ℕ) := (params n).d^t * (B n)^(params n).rounds n

/-- Bounds used by the printer, including arities of the graph calls. -/
theorem polynomial : ∀ᶠ n : ℕ in atTop, ∀ t ≤ (params n).rounds n,
    (∀ i ≤ block (L n)*t, baselines n t * S (L n) i ≤ n^14) ∧
    slots (L n) (baselines n t) (block (L n)*t) ≤ n^22 := by
  filter_upwards [L_atTop.eventually (eventually_ge_atTop 4096),
    B_le_log_log, L_atTop.eventually (D_le_rpow one_pos), copies_le one_pos] with n hl hb hD hc
  intro t ht
  let l := L n
  let r := baselines n t
  let a := (params n).rounds n
  let b := B n
  have hb' : b ≤ n := hb.trans ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _))
  have hn : 2 ≤ n := (B_ge_two n).trans hb'
  have hb1 : 1 ≤ b := by have : 2 ≤ b := B_ge_two n; omega
  have hd : (params n).d ≤ b ^ 4 := d_le le_rfl hD hc
  have hp : b^a ≤ n^2 := ((params n).pow_rounds_le (show 1 ≤ n by omega)).trans
    ((Nat.mul_le_mul_left n hb').trans_eq (sq n).symm)
  have hr : r ≤ (b^a)^5 := by
    calc
      _ ≤ (b^4)^t * b^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd t)
      _ ≤ (b^4)^a * b^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) ht)
      _ = (b^a)^5 := by rw [← pow_mul, mul_comm 4, pow_mul, ← pow_succ]
  have hi (i : ℕ) (h : i ≤ block l*t) : r * S l i ≤ n^14 := by
    have hs : S l i ≤ (b^a)^2 := calc
      _ ≤ S l (block l*t) := width_mono l h
      _ ≤ (b^2)^t := width_power hl t
      _ ≤ (b^2)^a := Nat.pow_le_pow_right (by positivity) ht
      _ = (b^a)^2 := by rw [← pow_mul, mul_comm, pow_mul]
    calc
      _ ≤ (b^a)^5 * (b^a)^2 := Nat.mul_le_mul hr hs
      _ ≤ (n^2)^5 * (n^2)^2 := by gcongr
      _ = _ := by ring
  refine ⟨hi, ?_⟩
  have ha : a ≤ n := Nat.find_min' ((params n).exists_le_cap n)
    ((Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (params n).two_le_B n)).trans
      (Nat.le_mul_of_pos_left _ (params n).one_le_P₀))
  have hk : block l ≤ b :=
    (indices hl).2.1.le.trans ((show depth l ≤ l by have hx : 64*depth l ≤ l := (depth_bounds hl).2; omega).trans
      Nat.lt_two_pow_self.le)
  have ht' : block l*t ≤ n^2 := (Nat.mul_le_mul (hk.trans hb') (ht.trans ha)).trans_eq (sq n).symm
  have hs : r * (∑ i ∈ Finset.range (block l*t), S l (i+1)) ≤ n^16 := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_card_nsmul _ _ (n^14) ?_).trans
    · rw [Finset.card_range, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ ht').trans_eq (by ring)
    · intro i hm
      exact hi (i+1) (Finset.mem_range.mp hm)
  have hr' : r ≤ n^16 := by
    apply (show r ≤ r*S l 0 from Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
    exact (hi 0 (Nat.zero_le _)).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hz : Ps l ≤ n^3 := (sizes hl).2.2.2.2.trans (Nat.pow_le_pow_left hb' 3)
  change slots l r (block l*t) ≤ _
  calc
    _ = 2 * (P₀ l*r + Ps l*(r*∑ i ∈ Finset.range (block l*t), S l (i+1))) := by
      unfold slots; ring
    _ ≤ 2 * (n^3*n^16 + n^3*n^16) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul ((sizes hl).2.2.2.1.trans hz) hr')
        (Nat.mul_le_mul hz hs))
    _ = 4*n^19 := by ring
    _ ≤ n^3*n^19 := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left hn _))
    _ = _ := by ring

end ExplicitMajority.Side
