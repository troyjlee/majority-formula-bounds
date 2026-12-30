import GeneralMajority.Survivors

/-! # One-scale parity shrinkage -/
namespace Strong
open Majority Complexity
open scoped Classical
noncomputable section

def unitCost (m : ℕ) := 5*(C₀+6/radius m+(1+4/radius m))
def fixedCost := 5*(C₀+6)
def parityCost (m : ℕ) := unitCost m + overhead m fixedCost

theorem fixed_pos : 0 < fixedCost := by have := one_le_C₀; unfold fixedCost; positivity
theorem parity_pos (m : ℕ) : 0 < parityCost m := by
  have := one_le_C₀; have := radius_pos m
  exact add_pos (by unfold unitCost; positivity) (overhead_pos _ fixed_pos.le)

namespace Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (P : Scale m) {p : ℝ}

def tickets (p : ℝ) (ms : List (Member ι)) (ρ : Restriction ι) : ℝ :=
  5*((live (fun i => Member.test i ↾ ρ) (ms.filter (fun i => decide (P.tinyTest p i))):ℝ) +
    (live (fun i => Member.test i ↾ ρ) (ms.filter (fun i => decide (P.medium p i))):ℝ) +
    ∑ₗ i ∈ ms, P.singletonCost p i ρ)

theorem tickets_nonneg (p : ℝ) (ms : List (Member ι)) (ρ) : 0 ≤ P.tickets p ms ρ :=
  mul_nonneg (by norm_num) (add_nonneg (by positivity) (List.sum_nonneg
    (List.forall_mem_map.mpr fun _ _ => P.singleton_nn _ _)))

theorem tickets_ok (p : ℝ) (ms : List (Member ι)) (f : BoolFn ι) (ρ : Restriction ι) (h : Intact ms ρ) :
    (Lxor (decisionList (fun i => Member.test i ↾ ρ) Member.label ms f) : ℝ) ≤
      Lxor f + P.tickets p ms ρ := by
  refine (isMeasure_Lxor.decisionList_le_live (fun i hi => (h i hi).Lxor_le) f).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply live_two _ ms (P.tinyTest p) (P.medium p) _ (fun i => P.singleton_nn i ρ)
  intro i hi h₁ h₂ varies
  rw [singletonCost,if_neg (not_or.mpr ⟨h₁,h₂⟩)]
  exact (h i hi).one_le_survives varies

theorem filteredSize (ms : List (Member ι)) (R : Member ι → Prop) [DecidablePred R] :
    (∑ₗ i ∈ ms.filter R, L i.test) ≤ ∑ₗ i ∈ ms, i.formula.size :=
  ((List.filter_sublist.map _).sum_le_sum (by simp)).trans
    (List.sum_le_sum fun _ _ => Member.L_test_le _)

theorem filteredMass (ms : List (Member ι)) (p : ℝ) :
    (∑ₗ i ∈ ms.filter (fun i => decide (P.medium p i)), Φ i.test) ≤ ∑ₗ i ∈ ms, P.between p i.formula := by
  refine (List.sum_le_sum (g := fun i => P.between p i.formula) ?_).trans
    ((List.filter_sublist.map _).sum_le_sum
      (List.forall_mem_map.mpr fun _ _ => P.between_nonneg _ _))
  intro i hi
  obtain ⟨⟨lo,up⟩,_⟩ := show P.medium p i from of_decide_eq_true (List.mem_filter.mp hi).2
  rw [between,if_pos lo,if_neg (not_lt.mpr up),sub_zero]
  exact (isMeasure_Φ.beq _ _).le

theorem tickets_mean (hp : 0 < p) (h1 : p ≤ 1) (ms : List (Member ι)) :
    (ℛ ι p).ex (P.tickets p ms) ≤ (∑ₗ i ∈ ms, p^2*(unitCost m*P.a*i.formula.size +
      30*(P.a/P.η)*P.between p i.formula)) + fixedCost*(P.η*P.W) := by
  have ha := P.a_pos
  have he := P.η_pos
  have hC := one_le_C₀
  have hr := radius_pos m
  let S := ∑ₗ i ∈ ms, i.formula.size
  let M := ∑ₗ i ∈ ms, P.between p i.formula
  have tiny : ((ℛ ι p).ex fun ρ => (live (fun i => Member.test i ↾ ρ)
      (ms.filter (fun i => decide (P.tinyTest p i))) : ℝ)) ≤ C₀*(1 + P.a*p^2*S) := by
    refine (ex_live_le hp h1 ha P.small Member.test _ ?_).trans ?_
    · intro i hi
      have h : i.formula.size ≤ P.l₀ p := of_decide_eq_true (List.mem_filter.mp hi).2
      exact ((le_div_iff₀' (pow_pos hp 2)).mp (i.L_test_le.trans h)).trans P.γ_tiny
    · exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_one₀ ha.le P.a_le)
        (mul_le_mul_of_nonneg_left (filteredSize ms (P.tinyTest p)) (by positivity))) (by linarith)
  have packed : ((ℛ ι p).ex fun ρ => (live (fun i => Member.test i ↾ ρ)
      (ms.filter (fun i => decide (P.medium p i))) : ℝ)) ≤ 6*P.a + 6*P.a/radius m * (p^2*S) + 2*(P.a/P.η)*p^2*M := by
    refine (packed_live hp h1 P.pos (show P.a = P.q^m from rfl) (show P.η = (P.a*P.q)^2 from rfl)
      (t := Member.test) (l := ms.filter (fun i => decide (P.medium p i))) ?_).trans ?_
    · intro i hi
      have h : P.medium p i := of_decide_eq_true (List.mem_filter.mp hi).2
      exact (mul_le_mul_of_nonneg_left i.L_test_le (sq_nonneg p)).trans h.2
    · rw [List.sum_map_mul_left]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (filteredSize ms (P.medium p)) (sq_nonneg p)) (by positivity)))
        (mul_le_mul_of_nonneg_left (P.filteredMass ms p) (by positivity))
  have single := List.sum_le_sum (l := ms) fun i _ => P.singleton hp h1 i
  rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left] at single
  unfold tickets
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_add,ex_listSum,
    List.sum_map_mul_left,List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left]
  unfold S at tiny packed
  unfold M at packed
  unfold unitCost fixedCost
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add tiny packed) single) (by norm_num : (0:ℝ) ≤ 5)).trans
  simp only [div_eq_mul_inv]
  linarith only [P.a_le,P.ηW,mul_le_mul_of_nonneg_left P.ηW (by linarith : 0 ≤ C₀)]

theorem parity (hp : 0 < p) (hp' : p ≤ P.γ) {F : DeMorganFormula ι} (large : P.l₂ p < F.size) :
    ((ℛ ι p).ex fun ρ => (Lxor (F.eval ↾ ρ) : ℝ)) ≤
      p^2*(parityCost m*P.a*F.size + 30*(P.a/P.η)*P.U p F + 2*P.price*P.V p F) := by
  have h := P.expected hp hp' isMeasure_Lxor Lxor_le_L (P.tickets p)
    (fun H => unitCost m*P.a*H.size + 30*(P.a/P.η)*P.between p H) fixed_pos.le
    (P.tickets_nonneg p) (P.tickets_ok p) (P.tickets_mean hp (hp'.trans P.γ_one)) large
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg p))
  simp only [between,U,massAbove,sumMaximal_add,sumMaximal_const_mul,sumMaximal_sub,
    sumMaximal_size,parityCost]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left P.η_le_a (overhead_pos m fixed_pos.le).le) (Nat.cast_nonneg (α := ℝ) F.size)]

end Scale
end
end Strong
