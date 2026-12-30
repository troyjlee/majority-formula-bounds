import GeneralMajority.Decision
import GeneralMajority.Segments

/-! # Potential at the upper cut -/
namespace Strong
open Majority Complexity
noncomputable section

def wasteCost (m : ℕ) := 3+2*tailCost m + overhead m 133952
theorem wasteCost_pos (m : ℕ) : 0 < wasteCost m := by
  unfold wasteCost
  exact add_pos (by have := tailCost_pos m; positivity) (overhead_pos _ (by norm_num))

namespace Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (P : Scale m) {p : ℝ}

theorem potential_charge (hp : 0 < p) (h1 : p ≤ 1) (i : Member ι) :
    (1+P.η)*((ℛ ι p).ex fun ρ => Φover P.θ (i.test ↾ ρ)) ≤
      p^2*((if P.s₂ p < i.formula.size then Φ i.formula.eval else 0) +
        ((3+2*tailCost m)*P.η)*i.formula.size) := by
  have he := P.η_pos
  have ht := tailCost_pos m
  have h := i.L_test_le
  have nz : 0 ≤ P.η*(p^2*i.formula.size) := by positivity
  split_ifs with big
  · have bound := ex_Φover_le_of_large hp h1 he h
      ((div_le_iff₀' (by positivity)).mp big.le) P.θ
    rw [show Φ i.test = Φ i.formula.eval from isMeasure_Φ.beq _ _] at bound
    refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (Φ_le_size i.formula) (by positivity : 0 ≤ P.η*p^2),
      mul_le_mul_of_nonneg_right P.η_le nz, mul_nonneg ht.le nz]
  · have sm : (P.η*p)^2 * L i.test ≤ 1 :=
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ((le_div_iff₀' (by positivity)).mp (le_of_not_gt big))
    have z := P.tail hp h1 sm
    refine (mul_le_mul (show 1+P.η ≤ 2 by linarith [P.η_le]) z
      (Law.ex_nonneg _ _ fun _ => Φover_nonneg _ _) zero_le_two).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ tailCost m*P.η*p^2),nz]

theorem waste (hp : 0 < p) (hp' : p ≤ P.γ) {F : DeMorganFormula ι} (large : P.l₂ p < F.size) :
    Φ F.eval ≤ massAbove (P.s₂ p) (P.l₂ p) F + wasteCost m*P.η*F.size + 2*P.price*P.V p F := by
  have h1 := hp'.trans P.γ_one
  have he := P.η_pos
  have hw := P.W_pos
  let Y := fun (ms : List (Member ι)) (ρ : Restriction ι) =>
    (1+P.η)*(∑ₗ i ∈ ms, Φover P.θ (i.test ↾ ρ)) + 133952*(P.η*P.W)
  have bound := P.expected hp hp' isMeasure_Φ Φ_le_L Y
    (fun H => (if P.s₂ p < H.size then Φ H.eval else 0) + ((3+2*tailCost m)*P.η)*H.size)
    (b := 133952) (by norm_num) ?nonneg ?ok ?mean large
  case nonneg =>
    intro ms ρ
    exact add_nonneg (mul_nonneg (by positivity) (List.sum_nonneg (by simp [Φover_nonneg]))) (by positivity)
  case ok =>
    intro ms f ρ simple
    apply (GeneralEdges.list_bound he P.η_le P.θ_pos.le simple f).trans_eq
    unfold Y
    rw [← P.W_eq]
    ring
  case mean =>
    intro ms
    unfold Y
    rw [Law.ex_add,Law.ex_const,Law.ex_const_mul,ex_listSum,← List.sum_map_mul_left]
    exact add_le_add (List.sum_le_sum fun i _ => P.potential_charge hp h1 i) le_rfl
  rw [ex_Φ_restrict hp.le h1,sumMaximal_add,sumMaximal_const_mul,sumMaximal_size,← massAbove] at bound
  have hI := mul_nonneg (show 0 ≤ p-p^2 by nlinarith) (totalInfluence_nonneg F.eval)
  unfold wasteCost
  exact le_of_mul_le_mul_left (by linarith only [bound,hI]) (pow_pos hp 2)

theorem waste_sum (hp : 0 < p) (hp' : p ≤ P.γ) {s l : ℝ} (hs : P.l₂ p ≤ s)
    (hl : P.l₂ p ≤ l) (F : DeMorganFormula ι) :
    massAbove s l F ≤ massAbove (P.s₂ p) (P.l₂ p) F + wasteCost m*P.η*F.size + 2*P.price*P.V p F := by
  have hw := wasteCost_pos m
  have he := P.η_pos
  refine (sumMaximal_mono F (w' := fun H => massAbove (P.s₂ p) (P.l₂ p) H +
    wasteCost m*P.η*H.size + 2*P.price*P.V p H) ?_).trans_eq ?_
  · intro H
    split_ifs with large
    · exact P.waste hp hp' (hs.trans_lt large)
    · exact add_nonneg (add_nonneg (massAbove_nonneg _) (by positivity))
        (mul_nonneg (mul_pos two_pos P.price_pos).le (P.V_nonneg _ _))
  · simp only [massAbove,V,mass,sumMaximal_add,sumMaximal_const_mul,sumMaximal_sub,sumMaximal_size,
      sumMaximal_sumMaximal F hl,sumMaximal_sumMaximal F (P.bands.trans hl)]

end Scale
end
end Strong
