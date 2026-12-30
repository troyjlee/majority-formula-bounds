import GeneralMajority.Defects
import GeneralMajority.Truncate

/-! # From intact lists to an expected measure at one scale

Each exceptional list pays for its two constant defaults. We truncate
each default separately, so the coefficient of the slack price is two.
-/
namespace Strong
open Majority Complexity
noncomputable section

def overhead (m : ℕ) (b : ℝ) := 2*D m + 8*(b + 2*segmentCost m)
theorem overhead_pos (m : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 < overhead m b := by
  unfold overhead; linarith [D_one m,segmentCost_pos m]

namespace Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (P : Scale m) {p : ℝ}
  {μ : BoolFn ι → ℝ}

theorem risk (hp : 0 < p) (hp' : p ≤ P.γ) (F : DeMorganFormula ι) :
    2*P.cap*Majority.failure p F.eval ≤
      p^2 * (2*D m*P.η*F.size + 2*P.price*(mass (P.l₀ p) F - Φ F.eval)) := by
  have h := P.cap_pos
  have hd := P.δ_pos
  have hg := P.γ_pos
  have e : P.cap = P.η / P.γ := (eq_div_iff hg.ne').mpr P.cap_eq
  refine (mul_le_mul_of_nonneg_left (P.fail hp hp' F) (by positivity)).trans_eq ?_
  rw [e,price,count]
  field_simp
  <;> ring

theorem list_expectation (hp : 0 < p) (hp' : p ≤ P.γ)
    (hm : IsMeasure μ) (hl : ∀ f, μ f ≤ L f) {ms : List (Member ι)}
    (size : ∑ₗ i ∈ ms, i.formula.size ≤ 2 * P.l₂ p)
    (f : BoolFn ι) (Y : Restriction ι → ℝ) (ny : ∀ ρ, 0 ≤ Y ρ)
    (ok : ∀ ρ, Intact ms ρ → μ (path ms f ↾ ρ) ≤ μ (f ↾ ρ) + Y ρ) :
    ((ℛ ι p).ex fun ρ => μ (path ms f ↾ ρ)) ≤
      ((ℛ ι p).ex fun ρ => μ (f ↾ ρ)) + (ℛ ι p).ex Y +
        2*P.cap*(∑ₗ i ∈ ms, Majority.failure p i.formula.eval) + 2*segmentCost m*(P.η*P.W) := by
  classical
  let X := fun (b : Bool) (ρ : Restriction ι) => (L (path ms (fun _ => b) ↾ ρ) : ℝ)
  have hc := P.cap_pos
  have excess_bound (b : Bool) :
      ((ℛ ι p).ex fun ρ => P.excess (X b ρ)) ≤ segmentCost m * (P.η*P.W) := by
    apply P.expected_excess hp hp'
    exact (mul_le_mul_of_nonneg_left (size_path size b) (sq_nonneg p)).trans_eq (by rw [l₂]; field_simp)
  have point (ρ : Restriction ι) : μ (path ms f ↾ ρ) ≤ μ (f ↾ ρ) + Y ρ +
      2*P.cap*(if ¬Intact ms ρ then 1 else 0) + P.excess (X false ρ) + P.excess (X true ρ) := by
    by_cases h : Intact ms ρ
    · have hx (b) : 0 ≤ P.excess (X b ρ) := by unfold X excess; positivity
      rw [if_neg (not_not.mpr h)]
      linarith only [ok ρ h,hx false,hx true]
    · rw [if_pos h]
      have part (b : Bool) : μ (path ms (fun _ => b) ↾ ρ) ≤ P.cap + P.excess (X b ρ) :=
        (hl _).trans (truncate_le (r_pos m) hc (Nat.cast_nonneg _))
      have both : μ (path ms f ↾ ρ) ≤ μ (f ↾ ρ) +
          (μ (path ms (fun _ => false) ↾ ρ) + μ (path ms (fun _ => true) ↾ ρ)) := by
        simp only [path,decisionList_restrict]
        exact hm.decisionList_le _ _
      linarith only [part true,part false,both,ny ρ]
  apply (Law.ex_mono _ point).trans
  simp only [Law.ex_add,Law.ex_const_mul,← Law.pr_eq]
  linarith only [excess_bound false,excess_bound true,
    mul_le_mul_of_nonneg_left (pr_not_intact_le (p := p) ms) (by positivity : 0 ≤ 2*P.cap)]

theorem expected (hp : 0 < p) (hp' : p ≤ P.γ)
    (hm : IsMeasure μ) (hl : ∀ f, μ f ≤ L f)
    (Y : List (Member ι) → Restriction ι → ℝ) (w : DeMorganFormula ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (ny : ∀ ms ρ, 0 ≤ Y ms ρ)
    (ok : ∀ ms f ρ, Intact ms ρ →
      μ (decisionList (fun i => Member.test i ↾ ρ) Member.label ms f) ≤ μ f + Y ms ρ)
    (mean : ∀ ms, (ℛ ι p).ex (Y ms) ≤ (∑ₗ i ∈ ms, p^2 * w i.formula) + b*(P.η*P.W))
    {F : DeMorganFormula ι} (large : P.l₂ p < F.size) :
    ((ℛ ι p).ex fun ρ => μ (F.eval ↾ ρ)) ≤
      p^2*(sumMaximal (P.l₂ p) w F + overhead m b * P.η * F.size + 2*P.price*P.V p F) := by
  have he := P.η_pos
  have hw := P.W_pos
  have hx := segmentCost_pos m
  let B := (b+2*segmentCost m)*(P.η*P.W)
  have hB : 0 ≤ B := by unfold B; positivity
  have one : 1 ≤ P.l₂ p := (one_le_div (pow_pos hp _)).mpr
    ((pow_le_one₀ hp.le (hp'.trans P.γ_one)).trans P.W_one)
  have total := le_of_segments (G := fun f => (ℛ ι p).ex fun ρ => μ (f ↾ ρ)) (B := B)
    (w := fun H => p^2*w H + p^2*(2*D m*P.η*H.size + 2*P.price*(mass (P.l₀ p) H - Φ H.eval)))
    one ?zero ?branch ?segment large
  case zero => exact Law.ex_le_const _ fun _ => (hm.const false).le
  case branch =>
    intro c f g
    exact le_add_of_le_of_nonneg ((Law.ex_mono _ fun ρ =>
      hm.gate_le c (f ↾ ρ) (g ↾ ρ)).trans_eq (Law.ex_add ..)) hB
  case segment =>
    intro ms f _ size
    have list := P.list_expectation hp hp' hm hl size f (Y ms) (ny ms)
      (fun ρ hr => by rw [path,decisionList_restrict]; exact ok ms _ ρ hr)
    have bad := List.sum_le_sum (l := ms) fun i _ => P.risk hp hp' i.formula
    rw [List.sum_map_mul_left] at bad
    rw [List.sum_map_add]
    unfold B
    linarith only [bad,list,mean ms]
  have factor : B/P.l₂ p = (b+2*segmentCost m)*P.η*p^2 := by unfold B l₂; field_simp
  simp only [mass,sumMaximal_add,sumMaximal_sub,sumMaximal_const_mul,sumMaximal_size,
    sumMaximal_sumMaximal F P.bands,factor] at total
  unfold V mass overhead
  linarith only [total]

end Scale
end
end Strong
