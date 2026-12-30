import ExplicitMajority.Pool.Agreement

/-!
# Side volume before copying

The sum of the reference prefix lengths is exact. The entire incoming
side level fits inside the allowance for the outward piece. The two
exceptional center sources each cost at most one ordinary allowance.
-/

namespace ExplicitMajority.Pool

open Side Global.Scale SlotTree Routing Finset

variable {l i r k : ℕ}

def prefixSize (l i k : ℕ) :=
  let G := capGroup (groupSize_pos l i) (show 0 < Ps l from Nat.two_pow_pos _)
  let x := reference (f := groupSize l i) (p := Ps l) (cut l i k)
  (capPass (K l) x G).count true + ((capEmits (K l) x G).map (List.count true)).sum

def quota (l r k : ℕ) := r * S l k * K l

theorem prefixSize_eq (hl : 4096 ≤ l) (hk : bottom l i ≤ k) (hi : k ≤ i) (r : ℕ) :
    (r*S l (bottom l i)) * prefixSize l i k = quota l r k := by
  have hz := (cut_le l hi).trans (cap_fits hl)
  unfold bottom at hk
  have hc := cut_eq hl (show i ≤ k+depth l by omega)
  simp only [prefixSize, count_capPass_add_capEmits, raw_group_ref _ _ hz, quota]
  rw [← mul_assoc, mul_assoc r, groupSize_mul]
  rw [mul_assoc, mul_comm (S l i), hc]
  ring

theorem outward_size (hl : 4096 ≤ l) (r i : ℕ) :
    4 * (r*S l i*Ps l) = quota l r (i+block l) := by
  rw [quota, width_period hl, (sizes hl).2.1, ← K_exact hl]
  ring

theorem center_size (hl : 4096 ≤ l) (r : ℕ) :
    4 * (r * P₀ l) ≤ quota l r (first l) := by
  have hz : 0 < U l^2 := Nat.pow_pos (Nat.two_pow_pos _)
  have hh : 4*Q l*2^l ≤ S l (first l)*U l^2 := by
    rw [width_first hl, Q, H, U, show 4 = (2:ℕ)^2 from rfl]
    simp only [← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm (u l)]
    have := first_log hl
    omega
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = 4 * r * (P₀ l * U l^2) := by ring
    _ = r * K l * (4*Q l*2^l) := by
      rw [(sizes hl).2.2.1, (sizes hl).2.1, ← K_exact hl]
      ring
    _ ≤ r * K l * (S l (first l)*U l^2) := Nat.mul_le_mul_left _ hh
    _ = _ := by rw [quota]; ring

theorem first_size (hl : 4096 ≤ l) (r : ℕ) :
    (depth l+2)*r*K l ≤ quota l r 1 := by
  have hh := depth_le_h hl
  rw [quota, width_one hl, mul_comm r]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hh.trans Nat.lt_two_pow_self.le))

theorem sources_le (hl : 4096 ≤ l) : 4*(depth l+4) ≤ Q l ∧ depth l+4 ≤ T l := by
  have hq : 64*(depth l+1) ≤ Q l := Nat.le_pow_clog (by decide) _
  have := depth_bounds hl
  have := base_le l
  omega

/-- Up to depth+1 inward or stationary sources, one outward source,
and two possible sources from the center. This leaves at least three
quarters of the slots free for padding. -/
theorem volume_bound {ι : Type} [Fintype ι] (hl : 4096 ≤ l) (d : ℕ)
    (hc : Fintype.card ι ≤ depth l+4) (v : ι → ℕ) (hv : ∀ i, v i ≤ quota l r k) :
    4 * ((∑ i, v i) * (2^l*d)) ≤ Ps l * ((d*r)*S l k) := by
  have hh : ∑ i, v i ≤ (depth l+4)*quota l r k := by
    refine (sum_le_sum (s := univ) (fun i _ => hv i)).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  calc
    _ ≤ 4 * ((depth l+4)*quota l r k*(2^l*d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)
    _ = (4*(depth l+4)) * (quota l r k*(2^l*d)) := by ring
    _ ≤ Q l * (quota l r k*(2^l*d)) := Nat.mul_le_mul_right _ (sources_le hl).1
    _ = _ := by rw [quota, (sizes hl).2.1, ← K_exact hl]; ring

end ExplicitMajority.Pool
