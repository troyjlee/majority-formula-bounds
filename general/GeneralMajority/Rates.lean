import GeneralMajority.Waste
import GeneralMajority.Parity

/-! # Telescoping the masses

Each rate spends some intermediate mass and twice the price times the
slack in its band. A reserve with four times the price accounts both
for this expense and for the term in the potential bound. -/
namespace Strong
open Majority Complexity Finset
noncomputable section

def lossCost (m : ℕ) := 262145 + wasteCost m
def shrinkCost (m : ℕ) := parityCost m + 30*lossCost m
theorem shrink_pos (m : ℕ) : 0 < shrinkCost m := by
  unfold shrinkCost lossCost; have := parity_pos m; have := wasteCost_pos m; positivity

namespace Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (P : Scale m)

def rate (j : ℕ) := P.γ^(2*j+1)
theorem rate_pos (j : ℕ) : 0 < P.rate j := pow_pos P.γ_pos _
theorem rate_le (j : ℕ) : P.rate j ≤ P.γ :=
  pow_le_of_le_one P.γ_pos.le P.γ_one (by omega)
theorem Wγ : P.W * P.γ ≤ 1 := by rw [mul_comm,P.γW]; exact mul_le_one₀ P.η_le P.pos.le P.le
theorem disjoint (j : ℕ) : P.l₂ (P.rate j) ≤ P.l₀ (P.rate (j+1)) := by
  have hg := P.γ_pos
  rw [l₂,l₀,show P.rate (j+1) = P.γ^2*P.rate j by unfold rate; ring,mul_pow,← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right P.Wγ (pow_pos hg 3).le,
    mul_le_mul_of_nonneg_right P.γ_one (sq_nonneg P.γ)]

def loss (j : ℕ) (F : DeMorganFormula ι) := P.U (P.rate j) F + 2*P.price*P.V (P.rate j) F
def reserve (j : ℕ) (F : DeMorganFormula ι) :=
  massAbove (P.l₀ (P.rate j)) (P.l₂ (P.rate j)) F + 4*P.price*mass (P.l₀ (P.rate j)) F

theorem spend (j : ℕ) (F : DeMorganFormula ι) :
    P.reserve (j+1) F + P.loss j F ≤ P.reserve j F + wasteCost m*P.η*F.size := by
  have e := P.disjoint j
  have h := P.waste_sum (P.rate_pos j) (P.rate_le j) e (e.trans P.bands) F
  have h' := mul_le_mul_of_nonneg_left (mass_anti F e) P.price_pos.le
  unfold reserve loss U V at *
  linarith only [h,h']

theorem good (F : DeMorganFormula ι) :
    ∃ j : ℕ, (j:ℝ) < P.count ∧ P.loss j F ≤ lossCost m*P.η*F.size := by
  let K := ⌈P.count⌉₊
  have step (k : ℕ) : P.reserve k F + ∑ j ∈ range k, P.loss j F ≤
      P.reserve 0 F + wasteCost m*P.η*k*F.size := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]; push_cast; linarith only [ih,P.spend k F]
  have hP := P.price_pos
  have last : 0 ≤ P.reserve K F :=
    add_nonneg (massAbove_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _))
  have first : P.reserve 0 F ≤ F.size + 4*P.price*F.size :=
    add_le_add (massAbove_le_size _) (mul_le_mul_of_nonneg_left (mass_le_size _) (by positivity))
  have extra : 1 + 4*P.price ≤ 262145*P.η*K := by
    unfold price
    linarith only [P.count_one,mul_le_mul_of_nonneg_left (Nat.le_ceil P.count) P.η_pos.le]
  obtain ⟨j,hj,h⟩ := exists_le_of_sum_le (f := fun i => P.loss i F)
    (g := fun _ => lossCost m*P.η*F.size) (s := range K) ⟨0,mem_range.mpr (Nat.ceil_pos.mpr P.count_pos)⟩ (by
      rw [sum_const,card_range,nsmul_eq_mul,lossCost]
      linarith only [first,last,step K,mul_le_mul_of_nonneg_right extra (Nat.cast_nonneg (α := ℝ) F.size)])
  exact ⟨j,Nat.lt_ceil.mp (mem_range.mp hj),h⟩

theorem shrink (F : DeMorganFormula ι) :
    ∃ j : ℕ, (j:ℝ) < P.count ∧ (P.l₂ (P.rate j) < F.size →
      ((ℛ ι (P.rate j)).ex fun ρ => (Lxor (F.eval ↾ ρ) : ℝ)) ≤
        P.rate j ^ 2 * (shrinkCost m * P.a * F.size)) := by
  obtain ⟨j,hj,h⟩ := P.good F
  refine ⟨j,hj,fun big => (P.parity (P.rate_pos j) (P.rate_le j) big).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  have hη := P.η_pos
  have mul : 1 ≤ 30*(P.a/P.η) := by linarith [(one_le_div hη).mpr P.η_le_a]
  have v := mul_le_mul_of_nonneg_right mul
    (mul_nonneg P.price_pos.le (P.V_nonneg (P.rate j) F))
  have u := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 30*(P.a/P.η))
  have eq : 30*(P.a/P.η)*(lossCost m*P.η*F.size) = 30*lossCost m*P.a*F.size := by field_simp
  rw [eq,loss] at u
  unfold shrinkCost
  linarith only [v,u]

end Scale
end
end Strong
