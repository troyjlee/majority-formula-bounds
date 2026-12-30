import ExplicitMajority.Side.Scales

/-!
# Periodic side widths

The identity S(i + ℓ) = 4 Q B S(i) controls the maximal column count even when
the number of rounds is much larger than the local gate size.
-/

namespace ExplicitMajority.Side

open Global.Scale

variable {l : ℕ}

theorem depth_bounds (hl : 4096 ≤ l) : 64 ≤ depth l ∧ 64*depth l ≤ l := by
  have hd : 64 ≤ depth l := Nat.le_sqrt.mpr hl
  exact ⟨hd, (Nat.mul_le_mul_right _ hd).trans (Nat.sqrt_le l)⟩

theorem q_le (l : ℕ) : q l ≤ 6 + depth l := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

theorem h_bounds (hl : 4096 ≤ l) :
    2 ≤ h l ∧ h l ≤ depth l + 5 ∧ l+2*depth l ≤ depth l*h l ∧
    depth l*h l ≤ l+3*depth l := by
  have hd := (depth_bounds hl).1
  have ht : l < (depth l+1)*(depth l+1) := Nat.lt_succ_sqrt _
  have hu := up_bounds l (show 0 < depth l by omega)
  have hx : up l (depth l) ≤ depth l + 3 := by
    apply le_of_mul_le_mul_right _ (show 0 < depth l by omega)
    nlinarith [hu.2]
  rw [h, mul_add, mul_comm (depth l) (up _ _)]
  omega

theorem indices (hl : 4096 ≤ l) :
    depth l < 2*block l ∧ block l < depth l ∧ 1 < first l ∧ first l < block l ∧
    extra l ≤ u l ∧ u l < extra l + h l := by
  obtain ⟨hd, hd'⟩ := depth_bounds hl
  obtain ⟨hh, hh', hb, hb'⟩ := h_bounds hl
  have ht : 0 < h l := by omega
  have hq := q_le l
  have hu := u_bounds l
  have he : 2+q l+l-u l ≤ block l*h l ∧ block l*h l < 2+q l+l-u l+h l :=
    up_bounds _ ht
  have hj : 2+q l+l-2*u l ≤ first l*h l ∧ first l*h l < 2+q l+l-2*u l+h l :=
    up_bounds _ ht
  unfold extra
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (h l))
    rw [mul_assoc]; omega
  · exact lt_of_mul_lt_mul_right (by omega : block l*h l < depth l*h l) (Nat.zero_le _)
  · exact lt_of_mul_lt_mul_right (by omega : 1*h l < first l*h l) (Nat.zero_le _)
  · exact lt_of_mul_lt_mul_right (by omega : first l*h l < block l*h l) (Nat.zero_le _)

theorem extra_bounds (hl : 4096 ≤ l) : U l < E₀ l * H l ∧ E₀ l ≤ U l := by
  have hi := indices hl
  rw [U, E₀, H, ← pow_add]
  exact ⟨Nat.pow_lt_pow_right (by decide) hi.2.2.2.2.2,
    Nat.pow_le_pow_right (by decide) hi.2.2.2.2.1⟩

theorem K_exact (hl : 4096 ≤ l) : K l * Q l = M l := by
  have := (depth_bounds hl).2
  have := q_le l
  have := u_bounds l
  rw [K, Q, ← pow_add, Nat.sub_add_cancel (by unfold mBits; omega)]
  rfl

theorem width_one (hl : 4096 ≤ l) : S l 1 = H l := by
  have hi := indices hl
  simp [S, widthBits, Nat.div_eq_of_lt (by omega : 1 < block l), H]

theorem width_first (hl : 4096 ≤ l) : S l (first l) = H l ^ first l := by
  have hi := indices hl
  simp [S, widthBits, Nat.div_eq_of_lt (by omega : first l < block l), H, pow_mul]

theorem width_period (hl : 4096 ≤ l) (i : ℕ) : S l (i + block l) = 4*Q l*2^l*S l i := by
  have hi := indices hl
  have hb : 0 < block l := by omega
  have hx : block l*h l ≤ 2+q l+l := by
    have h₁ := (depth_bounds hl).2
    have h₂ := (h_bounds hl).2.1
    have h₃ := (h_bounds hl).1
    have h₄ := u_bounds l
    have h₅ : block l*h l < 2+q l+l-u l+h l := (up_bounds _ (by omega : 0 < h l)).2
    omega
  rw [S, S, Q, show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add, ← pow_add]
  apply congrArg (fun j : ℕ => 2^j)
  rw [widthBits, widthBits, Nat.add_div_right _ hb, mul_add, mul_add, mul_one,
    mul_comm (h l) (block l), extra]
  omega

theorem width_final (hl : 4096 ≤ l) (t : ℕ) : S l (block l*t) = (4*Q l*2^l)^t := by
  induction t with
  | zero => simp [S, widthBits]
  | succ t ih => rw [Nat.mul_succ, width_period hl, ih, pow_succ']

theorem width_mono (l : ℕ) : Monotone (S l) := by
  intro i j hij
  unfold S widthBits
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add (Nat.mul_le_mul_left _ hij) (Nat.mul_le_mul_left _ (Nat.div_le_div_right hij)))

/-- Uniform bound through level 2k. -/
theorem width_retained (hl : 4096 ≤ l) {i : ℕ} (hi : i ≤ 2*depth l) :
    widthBits l i ≤ 2*(l+3*depth l) + 3*u l := by
  have hx := indices hl
  have hd : i/block l < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < block l)]
    omega
  refine Nat.add_le_add ((Nat.mul_le_mul_left _ hi).trans ?_) ?_
  · rw [← mul_assoc, mul_comm (h l) 2, mul_assoc, mul_comm (h l)]
    exact Nat.mul_le_mul_left _ (h_bounds hl).2.2.2
  · rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)

end ExplicitMajority.Side
