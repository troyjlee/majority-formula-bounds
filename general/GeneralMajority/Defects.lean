import GeneralMajority.Scale

/-! # Escaping the simple class at the lower cut -/
namespace Strong
open Majority Majority.SmallFormulas Complexity
noncomputable section

def D (m : ℕ) := C₀+1 + 8*(1+liveCost (order m))

theorem liveCost_pos (k : ℕ) : 0 < liveCost k := by
  have := C_pos (2*(k+1)); have := C₁_pos; unfold liveCost; positivity

theorem D_one (m : ℕ) : 1 ≤ D m := by
  unfold D; linarith [liveCost_pos (order m),one_le_C₀]

namespace Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (P : Scale m) {p : ℝ}

theorem fail (hp : 0 < p) (hp' : p ≤ P.γ) (F : DeMorganFormula ι) :
    failure p F.eval ≤ D m * P.γ * p^2 * F.size +
      65536/P.δ * p^2 * (mass (P.l₀ p) F - Φ F.eval) := by
  have hγ := P.γ_pos
  have hd := P.δ_pos
  have hp1 := hp'.trans P.γ_one
  have hC := one_le_C₀
  have hL := liveCost_pos (order m)
  have p2 := pow_pos hp 2
  let J := 65536/P.δ * p^2
  let B := (1+liveCost (order m))*P.γ^3
  let w := fun H : DeMorganFormula ι => J*Φ H.eval + ((C₀+1)*P.γ*p^2)*H.size
  have j0 : 0 ≤ J := by unfold J; positivity
  have gateDef := pr_gate_defect_le_linear (ι := ι) hp.le hp1 hd P.δ_one
  have cut (H : DeMorganFormula ι) (h : H.size ≤ P.l₀ p) :
      failure p H.eval ≤ C₀ * P.γ * p^2 * H.size :=
    failure_le_of_small hp hp1 hγ.le ((le_div_iff₀' p2).mp h)
  rcases le_or_gt (F.size:ℝ) (P.l₀ p) with h|h
  · rw [mass,sumMaximal_of_size_le h,sub_self,mul_zero,add_zero]
    exact (cut _ h).trans (by gcongr; unfold D; linarith)
  have hseg := le_of_segments (l := P.l₀ p) (G := fun f => failure p f + J*Φ f) (B := B) (w := w)
    ((one_le_div p2).mpr (pow_le_pow_left₀ hp.le hp' 2)) ?zero ?branch ?path h
  case zero =>
    simp [isMeasure_Φ.const,Majority.failure,show ∀ ρ, Simple ((fun _ => false : BoolFn ι) ↾ ρ)
      from fun _ => Simple.const false]
  case branch =>
    intro c f g
    exact (failure_gate_le gateDef c f g).trans (add_le_add le_rfl
      (P.δ_le.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  case path =>
    intro ms f sub size
    let tiny := fun i : Member ι => p^2 * i.formula.size ≤ P.τ
    let alive := fun ρ : Restriction ι => live (fun i => Member.test i ↾ ρ) (ms.filter tiny)
    have rare : ((ℛ ι p).pr fun ρ => alive ρ ≠ 0) ≤ liveCost (order m) * P.γ^3 := by
      refine (Law.pr_le_ex _ (φ := fun ρ => (alive ρ:ℝ)) (fun _ => Nat.cast_nonneg _)
        (fun _ e => Nat.one_le_cast.mpr (Nat.pos_of_ne_zero e))).trans ?_
      apply tiny_live hp hp1 hγ P.γ_small P.τ_pos P.budget (t := Member.test) (l := ms.filter tiny)
      · intro i hi
        exact (mul_le_mul_of_nonneg_left i.L_test_le p2.le).trans
          (of_decide_eq_true (List.mem_filter.mp hi).2)
      · rw [List.sum_map_mul_left]
        have hs : (∑ₗ i ∈ ms.filter tiny, (L i.test:ℝ)) ≤ 2 * P.l₀ p :=
          ((List.filter_sublist.map _).sum_le_sum (by simp)).trans
            ((List.sum_le_sum fun i _ => Member.L_test_le i).trans size)
        exact (mul_le_mul_of_nonneg_left hs p2.le).trans_eq (by rw [l₀];field_simp)
    have member (i : Member ι) (hi : i ∈ ms) :
        failure p i.formula.eval + J*Φ i.formula.eval + (if tiny i then 0 else P.δ) ≤ w i.formula := by
      have paid : (if tiny i then 0 else P.δ) ≤ P.γ*(p^2*i.formula.size) := by
        split_ifs with t
        · positivity
        · exact mul_le_mul_of_nonneg_left (le_of_not_ge t) hγ.le
      unfold w
      linarith only [cut _ (sub i hi),paid]
    have clean := (failure_path_le gateDef j0 tiny ms f).trans (add_le_add le_rfl (List.sum_le_sum member))
    have either : failure p (path ms f) ≤
        ((ℛ ι p).pr fun ρ => ¬ Simple (path ms f ↾ ρ) ∧ alive ρ = 0) +
        ((ℛ ι p).pr fun ρ => alive ρ ≠ 0) := Law.pr_le_add _ (by tauto)
    have hB : liveCost (order m)*P.γ^3 ≤ B := by unfold B; linarith [pow_pos hγ 3]
    unfold alive at rare either
    unfold J at *
    linarith only [rare,either,clean,hB]
  have factor : B/P.l₀ p = (1+liveCost (order m))*P.γ*p^2 := by unfold B l₀; field_simp
  unfold w at hseg
  rw [sumMaximal_add,sumMaximal_const_mul,sumMaximal_const_mul,sumMaximal_size,← mass,factor] at hseg
  unfold D
  unfold J at hseg
  linarith only [hseg]

end Scale
end
end Strong
