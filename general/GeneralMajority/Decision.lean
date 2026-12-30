import GeneralMajority.Scan

/-! # A decision-list bound with additive cost linear in 1/η -/

namespace GeneralEdges
open Complexity Majority Finset
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {t : α → BoolFn ι}
  {l : List α} {c : α → Bool} {θ η : ℝ}

def selector (t : α → BoolFn ι) (c : α → Bool) : List α → BoolFn ι → Data ι
  | [], f => fun x => (2,f x)
  | a::l, f => fun x => if t a x then (if c a then 1 else 0,f x) else selector t c l f x

theorem selector_spec (f : BoolFn ι) :
    let P := selector t c l f
    out ∘ P = decisionList t c l f ∧ fb ∘ P = f ∧
      lo ∘ P = decisionList t c l (fun _ => false) ∧ hi ∘ P = decisionList t c l (fun _ => true) := by
  dsimp only
  simp only [funext_iff,Function.comp_apply,← forall_and]
  intro x
  induction l with
  | nil => simp [selector,decisionList,out,fb,lo,hi]
  | cons a l ih =>
    cases ht : t a x
    · simpa [selector,decisionList,ht] using ih
    · cases hc : c a <;> simp [selector,decisionList,ht,hc,out,fb,lo,hi]

/-- The improved version of Note 151, Lemma 12.3. -/
theorem list_bound (hη : 0 < η) (h1 : η ≤ 1) (hθ : 0 ≤ θ)
    (simple : ∀ a ∈ l, Simple (t a)) (f : BoolFn ι) :
    Φ (decisionList t c l f) ≤ Φ f + (1+η)*(∑ₗ a ∈ l, Φover θ (t a)) + 133952/η * θ := by
  obtain ⟨T,hT,costT,insideT⟩ := partition c hθ simple
  let P := selector t c l f
  obtain ⟨e₁,e₂,e₃,e₄⟩ := selector_spec (c := c) (t := t) (l := l) f
  let N : ℝ := Fintype.card (Cube ι)
  have n : 0 < N := by unfold N; positivity
  let B := ∑ₗ a ∈ l, Φover θ (t a)
  have hg : interior (mask T) P out - interior (mask T) P fb ≤ N*B := by
    unfold P
    rw [norm_inside hT,norm_inside hT,e₁,e₂,← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (insideT f)) n.le
  have ha : interior (mask T) P lo + interior (mask T) P hi ≤ 2*(N*B) := by
    unfold P
    rw [norm_inside hT,norm_inside hT,e₃,e₄,← mul_add,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ n.le
    have q (b : Bool) := insideT fun _ => b
    simp only [show ∀ (b : Bool) (ρ : Restriction ι), (fun _ => b : BoolFn ι) ↾ ρ =
      fun _ => b from fun _ _ => rfl, isMeasure_Φ.const, Law.ex_const, zero_add] at q
    exact (add_le_add (q false) (q true)).trans_eq (two_mul _).symm
  have h := partition_bound (stable hT) P hη h1 hg ha
  unfold P at h
  rw [norm_full,norm_full,e₁,e₂] at h
  simp only [weight] at h
  rw [ex_unif,div_le_iff₀ n] at costT
  apply le_of_mul_le_mul_left _ n
  unfold B N at *
  linarith only [h, mul_le_mul_of_nonneg_left costT (show 0 ≤ 299/η by positivity),
    show (299:ℝ)/η*448 = 133952/η by ring,
    show 299/η * (448*θ * (Fintype.card (Cube ι) : ℝ)) =
        (Fintype.card (Cube ι) : ℝ) * (133952/η * θ) by ring]

end
end GeneralEdges
