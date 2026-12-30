import GeneralMajority.Segments

/-! # Costs paid by intact segments for parity leaves -/

namespace Strong
open Majority Complexity
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {p : ℝ}

/-- Partition a list of live tests into two sublists and a residual
charge. In either sublist, an earlier hit can only disappear. -/
theorem live_two {α : Type} (t : α → BoolFn ι) (ms : List α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (X : α → ℝ) (hn : ∀ i, 0 ≤ X i)
    (h : ∀ i ∈ ms, ¬P i → ¬Q i → ¬IsConstant (t i) → 1 ≤ X i) :
    (live t ms:ℝ) ≤ (live t (ms.filter P):ℝ) + (live t (ms.filter Q):ℝ) + ∑ₗ i ∈ ms, X i := by
  classical
  unfold live
  generalize (fun _ => True : (ι → Bool) → Prop) = A
  induction ms generalizing A with
  | nil => simp [liveOn]
  | cons i ms ih =>
    let B := fun x => A x ∧ t i x = false
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) B
    have more (s : List α) : (liveOn t s B:ℝ) ≤ liveOn t s A :=
      Nat.cast_le.mpr (liveOn_mono _ fun _ hx => hx.1)
    let e := if ¬IsConstant (t i) ∧ ∃ x, A x ∧ t i x = true then (1:ℕ) else 0
    have splitHead (s : List α) :
        (liveOn t (i::s) A:ℝ) = (e:ℝ) + liveOn t s B := by
          rw [liveOn,Nat.cast_add]; unfold e B; split_ifs <;> simp_all only [↓reduceIte]
    have pay (h₁ : ¬P i) (h₂ : ¬Q i) : (e:ℝ) ≤ X i := by
      unfold e; split
      · rename_i fire; simpa using h i List.mem_cons_self h₁ h₂ fire.1
      · simpa using hn i
    rw [List.map_cons,List.sum_cons,splitHead]
    by_cases h₁ : P i <;> by_cases h₂ : Q i <;>
      simp only [List.filter_cons,decide_eq_true_eq,h₁,h₂,↓reduceIte,splitHead] <;>
      first | linarith only [rest,more (ms.filter P),more (ms.filter Q),hn i,Nat.cast_nonneg (α := ℝ) e]
            | linarith only [rest,more (ms.filter P),more (ms.filter Q),pay h₁ h₂]

namespace Scale
variable (P : Scale m)

def tinyTest (p : ℝ) (i : Member ι) := i.formula.size ≤ P.l₀ p
def medium (p : ℝ) (i : Member ι) :=
  (P.l₀ p < i.formula.size ∧ i.formula.size ≤ P.s₂ p) ∧ p^2*i.formula.size ≤ radius m

open scoped Classical in
def singletonCost (p : ℝ) (i : Member ι) (ρ : Restriction ι) :=
  if P.tinyTest p i ∨ P.medium p i then 0 else survives (i.test ↾ ρ)

def between (p : ℝ) (H : DeMorganFormula ι) :=
  (if P.l₀ p < H.size then Φ H.eval else 0) - if P.s₂ p < H.size then Φ H.eval else 0

theorem between_nonneg (p : ℝ) (H : DeMorganFormula ι) : 0 ≤ P.between p H := by
  unfold between
  have := P.levels (p := p)
  split_ifs <;> linarith [isMeasure_Φ.nonneg H.eval]

theorem singleton_nn (i : Member ι) (ρ) : 0 ≤ P.singletonCost p i ρ := by
  unfold singletonCost; split_ifs; exacts [le_rfl,survives_nonneg _]

theorem singleton (hp : 0 < p) (h1 : p ≤ 1) (i : Member ι) :
    ((ℛ ι p).ex fun ρ => P.singletonCost p i ρ) ≤
      (1+4/radius m)*P.a*p^2*i.formula.size + 4*(P.a/P.η)*p^2*P.between p i.formula := by
  have ha := P.a_pos
  have he := P.η_pos
  have hr := radius_pos m
  have hu := P.between_nonneg p i.formula
  by_cases done : P.tinyTest p i ∨ P.medium p i
  · simp only [singletonCost,if_pos done,Law.ex_const]; positivity
  have lo : P.l₀ p < i.formula.size := not_le.mp (fun h => done (.inl h))
  simp only [singletonCost,if_neg done]
  have z : 0 ≤ P.a*p^2*i.formula.size := by positivity
  have y : 0 ≤ (4/radius m)*P.a*p^2*i.formula.size := by positivity
  by_cases big : P.s₂ p < i.formula.size
  · apply (Law.ex_le_const _ fun _ => min_le_left _ _).trans
    have h := (div_lt_iff₀' (by positivity : 0 < (P.η*p)^2)).mp big
    have el : P.η^2 ≤ P.a := (pow_le_of_le_one he.le P.η_le two_ne_zero).trans P.η_le_a
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [h,y,mul_le_mul_of_nonneg_right el (by positivity : 0 ≤ p^2*i.formula.size)]
  have heavy : radius m ≤ p^2*i.formula.size :=
    le_of_not_ge fun h => done (.inr ⟨⟨lo,not_lt.mp big⟩,h⟩)
  have charge : 4*P.a ≤ 4/radius m * P.a*p^2*i.formula.size := by
    field_simp
    <;> linarith
  have e : P.between p i.formula = Φ i.test := by
    rw [between,if_pos lo,if_neg big,sub_zero]; exact (isMeasure_Φ.beq _ _).symm
  rw [e]
  have non := isMeasure_Φ.nonneg i.test
  have norm : (p*totalInfluence i.test)^2 ≤ 4*(p^2*Φ i.test) := by
    rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left (totalInfluence_sq_le_Φ i.test) (sq_nonneg p),
      mul_nonneg (sq_nonneg p) non]
  have ya := young_live P.pos ha (show P.η = (P.a*P.q)^2 from rfl) norm
  calc
    _ ≤ 4*(p*totalInfluence i.test) := by
      rw [← ex_totalInfluence_restrict hp.le h1,← Law.ex_const_mul]
      exact Law.ex_mono _ fun _ => min_le_right _ _
    _ ≤ _ := by
      have up := le_div_self (mul_nonneg hp.le (totalInfluence_nonneg i.test)) P.pos P.le
      linarith only [z,charge,up,ya]


end Scale
end
end Strong
