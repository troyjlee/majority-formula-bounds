import GeneralMajority.Growth
import Majority.SymmetricFunctions.Survival
import Majority.Background.RareVariables

/-! # Surviving middle jumps

The only parity lower bounds used here are the quadratic estimate for a
middle jump and its survival under a random restriction (Note 151).
-/

namespace Strong
open Majority Complexity Filter
noncomputable section

variable {k n m : ℕ}

theorem quadratic {G : DeMorganFormula (Fin (2*k))} (jump : JumpsAt G.eval k) :
    (k:ℝ)^2 ≤ 10^44 * G.size := by
  have h : (Lxor G.eval:ℝ) ≤ G.size := (Lxor_le_L G.eval).trans (Nat.cast_le.mpr (L_le_size G))
  exact (jump.sq_le_Lxor (Fintype.card_fin _)).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem Scale.middle (P : Scale m) {G : DeMorganFormula (Fin (2*k))}
    (jump : JumpsAt G.eval k) (hk : (1:ℝ) ≤ k)
    (cuts : ∀ j : ℕ, (j:ℝ) < P.count → 10^45*P.l₂ (P.rate j) ≤ k) :
    (k:ℝ)^2 ≤ 4*10^44 * (shrinkCost m * P.a * G.size) := by
  obtain ⟨j,hj,shrink⟩ := P.shrink G
  have pos := P.rate_pos j
  have one := (P.rate_le j).trans P.γ_one
  have cut := cuts j hj
  have large : P.l₂ (P.rate j) < G.size := by
    have h : (k:ℝ) ≤ (k:ℝ)^2 := le_self_pow₀ hk two_ne_zero
    linarith only [h,hk,quadratic jump,cut]
  have many : 16 ≤ (P.rate j)^2 * (k:ℝ) := by
    rw [Scale.l₂,← mul_div_assoc,div_le_iff₀ (pow_pos pos _)] at cut
    linarith only [cut,P.W_one]
  have lower := jump.le_ex_Lxor_restrict (Fintype.card_fin _) pos.le one
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  linarith only [lower,shrink large,mul_le_mul_of_nonneg_right many (Nat.cast_nonneg (α := ℝ) k)]

/-- A single constant works simultaneously for all middle jumps. -/
theorem middle_bound {c : ℝ} (hc : 0 < c) (hc' : c < 1/80) :
    ∃ B : ℝ, 0 < B ∧ ∀ n k : ℕ, 2 ≤ n → n ≤ 3*k →
      ∀ G : DeMorganFormula (Fin (2*k)), JumpsAt G.eval k →
        (k:ℝ)^2 * (Real.log n)^c ≤ B * G.size := by
  obtain ⟨m,hm,pow⟩ := choose_power hc hc'
  obtain ⟨N,big⟩ := eventually_atTop.mp (eventually_scale hm pow)
  let small := (Real.log (N+1:ℕ))^c
  have small0 : 0 ≤ small := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hcst := shrink_pos m
  refine ⟨10^44*small + 4*10^44*shrinkCost m,by positivity,?_⟩
  intro n k hn hnk G jump
  have hs : 0 ≤ (G.size:ℝ) := Nat.cast_nonneg _
  have log0 := Real.log_natCast_nonneg n
  rw [add_mul]
  rcases le_or_gt N n with h|h
  · obtain ⟨P,a,cuts⟩ := big n h
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have mid := P.middle jump hk fun j hj => by
      have hnk' : (n:ℝ) ≤ 3*k := by exact_mod_cast hnk
      linarith only [cuts j hj,hnk',hk]
    apply le_add_of_nonneg_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right mid (Real.rpow_nonneg log0 c),
      mul_le_mul_of_nonneg_right a (mul_nonneg hcst.le hs)]
  · have mon : (Real.log n)^c ≤ small :=
      Real.rpow_le_rpow log0 (Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : n ≤ N+1))) hc.le
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact (mul_le_mul (quadratic jump) mon (Real.rpow_nonneg log0 c) (by positivity)).trans_eq (by ring)

/-- Remove all but 2⌊n/2⌋ inputs by fixing the other inputs to zero. -/
theorem reduce_jump (hn : 2 ≤ n) (F : DeMorganFormula (Fin n)) (hj : JumpsAt F.eval (n/2)) :
    ∃ G : DeMorganFormula (Fin (2*(n/2))), JumpsAt G.eval (n/2) ∧ G.size ≤ F.size := by
  obtain ⟨G,pad,weights,eval,_,size⟩ := exists_rare_variables F false
    (r := 2*(n/2)) (by rw [Fintype.card_fin]; omega)
  refine ⟨G,?_,?_⟩
  · intro x y hx hy
    rw [eval,eval]
    exact hj _ _ (by simpa [weights] using hx) (by simpa [weights] using hy)
  · rw [Fintype.card_fin] at size
    exact Nat.le_of_mul_le_mul_left
      (size.trans (Nat.mul_le_mul_right _ (show 2*(n/2) ≤ n by omega))) (by omega)

/-- Arbitrary binary De Morgan formulas, with no monotonicity assumption. -/
theorem jump_bound {c : ℝ} (hc : 0 < c) (hc' : c < 1/80) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, ∀ F : DeMorganFormula (Fin n), JumpsAt F.eval (n/2) →
      b * (n:ℝ)^2 * (Real.log n)^c ≤ F.size := by
  obtain ⟨B,hB,h⟩ := middle_bound hc hc'
  refine ⟨(9*B)⁻¹,by positivity,?_⟩
  intro n F jump
  rcases lt_or_ge n 2 with hn|hn
  · interval_cases n <;> simp [Real.zero_rpow hc.ne']
  obtain ⟨G,hG,hs⟩ := reduce_jump hn F jump
  have kn : n ≤ 3*(n/2) := by omega
  have eq : (n:ℝ) ≤ 3*↑(n/2 : ℕ) := by exact_mod_cast kn
  have pos := Real.rpow_nonneg (Real.log_natCast_nonneg n) c
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) eq 2) pos,
    h n _ hn kn G hG,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hB.le]

end
end Strong
