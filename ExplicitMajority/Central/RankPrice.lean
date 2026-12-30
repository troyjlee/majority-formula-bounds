import ExplicitMajority.Central.Delivery

/-!
# Charging a routed band on the actual raw columns

Each pairing pays once for the AND and once for the OR. A signed rank
outside its cap is a constant. The bounds allow empty lists, caps above
the column height and arbitrary nonnegative input prices.
-/

namespace ExplicitMajority.Central

open Finset Formula Pool

variable {α : Type} {n p : ℕ}

theorem padded_price (c : α → ℕ) (a b : List (Formula α)) :
    (∑ k, (padded a b (max a.length b.length) k).charge c) =
      value (Formula.charge c) a + value (Formula.charge c) b := by
  simp only [padded, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [sample_sum (Formula.charge c) a _ rfl (le_max_left _ _),
      sample_sum (Formula.charge c) b _ rfl (le_max_right _ _)]

noncomputable def rankPrice (c : α → ℕ) (a b : List (Formula α)) (L : ℕ) :=
  ((value (Formula.charge c) a + value (Formula.charge c) b:ℕ):ℝ) *
    (L:ℝ)^(γ-1) * Real.log (2*(max a.length b.length:ℕ))^2

theorem rank_bound : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} (c : α → ℕ) (a b : List (Formula α))
    (L : ℕ) (h : Bool) (q : ℕ),
    (((rank c a b L h q).charge c:ℕ):ℝ) ≤ C * rankPrice c a b L := by
  obtain ⟨C,hC,hg⟩ := charge_cappedComparison_le
  refine ⟨C,hC,?_⟩
  intro α c a b L h q
  let N := max a.length b.length
  let w := fun k => (padded a b N k).charge c
  dsimp only [rank]
  split
  · rename_i hq
    rw [charge_subst, rankPrice, ← padded_price, ← mul_assoc, ← mul_assoc]
    refine hg N L w _ (List.mem_map.mpr ?_)
    cases h
    · refine ⟨q+L, List.mem_range.mpr (by omega), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, show (q:ℤ)+L+1-L = q+1 by ring]
      rfl
    · refine ⟨L-1-q, List.mem_range.mpr (by omega), ?_⟩
      simp only [↓reduceIte, show ((L-1-q:ℕ):ℤ)+1-L = -q by omega]
      rfl
  · rw [Formula.charge, Nat.cast_zero]
    have := Real.rpow_nonneg (Nat.cast_nonneg L) (γ-1)
    unfold rankPrice
    positivity

noncomputable def columnPrice (c : α → ℕ) (B : Lists α n) (L K : ℕ) (j : Fin n) :=
  rankPrice c (B false false j) (B false true j) L +
  rankPrice c (B true false j) (B true true j) K

theorem wire_bound : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} {n : ℕ} (c : α → ℕ)
    (B : Lists α n) (L K : ℕ) (h swap : Bool) (j : Fin n) (q : ℕ),
    (((wire c B L K swap h j q).charge c:ℕ):ℝ) ≤ C * columnPrice c B L K j := by
  obtain ⟨C,hC,hb⟩ := rank_bound
  refine ⟨C,hC,?_⟩
  intro α n c B L K h swap j q
  cases swap <;> cases h <;> simp only [wire, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    Bool.not_false, Formula.charge, Nat.cast_add, columnPrice, mul_add]
  all_goals first
    | exact add_le_add (hb _ _ _ _ _ _) (hb _ _ _ _ _ _)
    | rw [add_comm]; exact add_le_add (hb _ _ _ _ _ _) (hb _ _ _ _ _ _)

theorem delivery_bound : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} {n p : ℕ} (c : α → ℕ)
    (B : Lists α n) (L K : ℕ) (π : Edge n p) (lo hi : ℕ) (h : Bool),
    ((∑ k, value (Formula.charge c) (deliver c B L K π lo hi h k):ℕ):ℝ) ≤
      C * ((hi-lo:ℕ):ℝ) * ∑ j, columnPrice c B L K j := by
  obtain ⟨C,hC,hb⟩ := wire_bound
  refine ⟨2*C,by positivity,?_⟩
  intro α n p c B L K π lo hi h
  rw [deliver_value, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Nat.cast_sum]
  simp only [Nat.cast_add]
  refine (sum_le_sum (s := Ico lo hi) (fun q _ =>
    add_le_add (hb c B L K h false j q) (hb c B L K h true j q))).trans_eq ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  ring

end ExplicitMajority.Central
