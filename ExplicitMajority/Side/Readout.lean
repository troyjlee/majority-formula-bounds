import ExplicitMajority.Side.Levels

/-!
# Separation at the retained prefix

Sum the supplied per-level budgets over every omitted level. The bound is
independent of the number of rounds. Both signs use the same argument.
-/

namespace ExplicitMajority.Side

open Global Global.Scale

variable {l : ℕ}

/-- Total wires on both signs through side level t. -/
def slots (l r t : ℕ) :=
  2 * r * (P₀ l + Ps l * ∑ i ∈ Finset.range t, S l (i+1))

theorem kept_bound (hl : 4096 ≤ l) {t : ℕ} (ht : t ≤ 2*depth l) (r : ℕ) :
    4 * (slots l r t + r) ≤ (2^l)^6*r := by
  have hd := (depth_bounds hl).2
  have hu := u_bounds l
  let w := 2*(l + 3*depth l) + 3*u l
  let z := depth l + 1 + w
  have ht' : t ≤ 2^(depth l + 1) := by
    rw [pow_succ']
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le))
  have hs : (∑ i ∈ Finset.range t, S l (i+1)) ≤ 2^z := by
    apply (Finset.sum_le_card_nsmul _ _ (2^w) ?_).trans
    · rw [Finset.card_range, smul_eq_mul, show z = depth l + 1 + w from rfl, pow_add 2 (depth l + 1) w]
      exact Nat.mul_le_mul_right _ ht'
    · intro i hi
      exact Nat.pow_le_pow_right (by decide) (width_retained hl ((Finset.mem_range.mp hi).trans_le ht))
  have hp := (sizes hl).2.2.2
  let b := (2^l)^3*2^z
  have hb : 1 ≤ b := by unfold b; exact Nat.one_le_of_lt (by positivity)
  have hc : P₀ l ≤ b := hp.1.trans (hp.2.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have he : 32*b ≤ (2^l)^6 := by
    unfold b
    rw [show (32:ℕ) = 2^5 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold z w
    omega
  have htot : P₀ l + Ps l * ∑ i ∈ Finset.range t, S l (i+1) ≤ b + b :=
    Nat.add_le_add hc (Nat.mul_le_mul hp.2 hs)
  unfold slots
  apply le_trans _ (Nat.mul_le_mul_right _ he)
  calc
    _ ≤ 4 * (2*r*(b+b) + r) := by gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left r hb]

/-- All side levels beyond z, with budgets in division-free form. -/
def TailBudget (l r z count : ℕ) : Prop :=
  ∃ (t : ℕ) (e : ℕ → ℕ), count = ∑ i ∈ Finset.range t, e i ∧
    ∀ i < t, e i * (U l * H l ^ (z+i+1)) ≤ r*A l

private theorem tail_sum {t r : ℕ} (e : ℕ → ℕ)
    (he : ∀ i < t, e i * 2^(i+1) ≤ r) : ∑ i ∈ Finset.range t, e i ≤ r := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    have h := ih (fun i => 2*e (i+1)) (fun i hi => by
      rw [mul_comm 2, mul_assoc, ← pow_succ']
      exact he (i+1) (by omega))
    rw [← Finset.mul_sum] at h
    have hh := he 0 (by omega)
    norm_num at hh
    omega

theorem H_power (hl : 4096 ≤ l) : 2^l ≤ H l ^ depth l := by
  rw [H, ← pow_mul, mul_comm (h l)]
  exact Nat.pow_le_pow_right (by decide) (by have := (h_bounds hl).2.2.1; omega)

theorem omitted (hl : 4096 ≤ l) {r count : ℕ}
    (h : TailBudget l r (2*depth l) count) : 4 * count ≤ r := by
  obtain ⟨t, e, rfl, he⟩ := h
  rw [Finset.mul_sum]
  apply tail_sum
  intro i hi
  have hu : 4 ≤ U l := by
    have := u_bounds l
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ u l by omega)
  have hh : 2 ≤ H l :=
    Nat.le_self_pow (by have := (h_bounds hl).1; omega) _
  have ha : A l ≤ H l ^ (2*depth l) := by
    rw [mul_comm, pow_mul]
    exact (A_le hl).trans (Nat.pow_le_pow_left (H_power hl) _)
  have hpos : 0 < A l := Schedule.Exact.dyadic_pos _ _
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = e i * (4 * (A l * 2^(i+1))) := by ring
    _ ≤ e i * (U l * (H l^(2*depth l) * H l^(i+1))) := by gcongr
    _ = e i * (U l * H l ^ (2*depth l+i+1)) := by rw [← pow_add, add_assoc]
    _ ≤ r * A l := he i hi

end ExplicitMajority.Side
