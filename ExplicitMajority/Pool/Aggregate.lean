import ExplicitMajority.Pool.Capacity
import ExplicitMajority.Pool.Copy
import ExplicitMajority.Pool.SideOne

/-!
# Next-round side budgets

Sum the certified source allowances and then copy the lists. Account
for one partial lane block per type before placing the next round's
padding. Type counts and source counts are separate.
-/

namespace ExplicitMajority.Pool

open Side Global.Scale Finset Filter Schedule.Exact

variable {l r k i : ℕ}

theorem paid_sum {ι : Type} [Fintype ι] (hl : 4096 ≤ l)
    (hc : Fintype.card ι ≤ depth l+4) (x : ι → ℕ) (hx : ∀ i, paid l r 1 k (x i)) :
    (∑ i, x i) * (2^l*copies l) * (U l*H l^k) ≤ (copies l*r)*A l := by
  have ht : 0 < T l := by have := two_le_T l; omega
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = ∑ i, T l^1 * (2^l*copies l) * x i * (U l*H l^k) := by
      rw [← sum_mul, ← mul_sum, pow_one]; ring
    _ ≤ ∑ _ : ι, (copies l*r)*A l := sum_le_sum fun i _ => hx i
    _ ≤ _ := by
      rw [sum_const, card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hc.trans (sources_le hl).2)

theorem first_paid {x : ℕ} {b : ℝ} (hx : (x:ℝ) ≤ b)
    (hb : (T l:ℝ)^1 * (2^l*copies l:ℕ) * b * (U l*H l:ℕ) ≤ ((copies l*r)*A l:ℕ)) :
    paid l r 1 1 x := by
  unfold paid
  rw [pow_one (H l)]
  have ht := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by positivity : (0:ℝ) ≤ (T l:ℝ)^1 * (2^l*copies l:ℕ)))
    (Nat.cast_nonneg (U l*H l))).trans hb
  exact_mod_cast ht

theorem type_room (hl : 4096 ≤ l) : 2*H l ≤ Ps l := by
  have := depth_bounds hl
  have := h_bounds hl
  rw [Ps, H, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Once the output family is enumerated, it suffices to verify the list
multiplicities, the number of types, and that the incoming pieces account
for its marks and volume. Both post-copy numerical invariants follow. -/
theorem next_level (b : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r k : ℕ}, 0 < r →
    ∀ {ι τ : Type} [Fintype ι] [Fintype τ],
    Fintype.card ι ≤ depth l+4 → Fintype.card τ ≤ T l^b →
    ∀ (x v : ι → ℕ), (∀ i, paid l r 1 k (x i)) → (∀ i, v i ≤ quota l r k) →
    ∀ X : τ → Profile (width l (copies l*r) k),
    (∀ j, (X j).shape.lists ≤ r*S l k) → marks X ≤ ∑ i, x i → volume X ≤ ∑ i, v i →
    let Y := fun j => (X j).expand (2^l*copies l)
    marks Y * (U l*H l^k) ≤ (copies l*r)*A l ∧
      4*volume Y ≤ Ps l*((copies l*r)*S l k) ∧
      (∀ j, (Y j).shape.lists ≤ width l (copies l*r) k) ∧
      fineHeight Y (2^laneBits l k) ≤ Ps l := by
  filter_upwards [H_reserve b, eventually_ge_atTop 4096] with l ht hl
  intro r k hr ι τ iτ tτ hc hc' x v hx hv X hn hm hv' Y
  have hd : 0 < copies l := dyadic_pos _ _
  have hz : 0 < width l (copies l*r) k := Inputs.width_pos (Nat.mul_pos hd hr) _
  have hm' : marks Y * (U l*H l^k) ≤ (copies l*r)*A l := by
    unfold Y
    rw [marks_expand]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)).trans (paid_sum hl hc x hx)
  have hvol : 4*volume Y ≤ Ps l*((copies l*r)*S l k) := by
    unfold Y
    rw [volume_expand]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv')).trans
      (volume_bound hl _ hc v hv)
  have ht' (j : τ) : (Y j).shape.lists ≤ width l (copies l*r) k := by
    apply (hn j).trans
    rw [width_eq]
    refine le_max_of_le_right ?_
    rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
  refine ⟨hm', hvol, ht', fine_fits Y hz (Nat.two_pow_pos _) ht' ?_⟩
  have htyp : 2 * Fintype.card τ ≤ Ps l :=
    (Nat.mul_le_mul_left _ (hc'.trans ht)).trans (type_room hl)
  have hpad := Nat.mul_le_mul_right ((copies l*r)*S l k) htyp
  rw [mul_assoc 2] at hpad
  rw [width_mul]
  omega

end ExplicitMajority.Pool
