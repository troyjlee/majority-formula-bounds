import GeneralMajority.Cells

/-! # Reading the designated tests

After any partial assignment, a simple test either cannot fire or fires with
probability ≥ 1/4. The credit below accounts for the second moment of the
number of distinct bits read up to the first hit. -/

namespace GeneralEdges
open Complexity Majority Majority.Slack Finset
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem dense {t : BoolFn ι} (ht : Simple t) (ρ : Restriction ι)
    (fires : ∃ y, (t ↾ ρ) y = true) :
    1 ≤ 4 * (unif (Cube ι)).pr fun y => (t ↾ ρ) y = true := by
  have block : IsBlockMap ρ.fill := by
    intro i
    by_cases hi : i ∈ Majority.free ρ
    · exact .inr ⟨i,fun x => by simp [fill_flipAt,hi]⟩
    · exact .inl fun x => by simp [fill_flipAt,hi]
  obtain ⟨z,hz⟩ := fires
  have h : Simple (t ↾ ρ) := ht.comp block
  obtain ⟨k,φ,hφ,π,hπ,e⟩ := h.not
  have he (x) : (t ↾ ρ) x = true ↔ φ.eval (π x) = false := by
    change (t ↾ ρ) x = true ↔ (fun v => φ.eval (π v)) x = false
    rw [← e]
    simp
  obtain ⟨i,j,hij⟩ := form_zero hφ _ ((he z).mp hz)
  refine (fibre_is_dense (fun x b => π x (cond b i j))
    (fun x y w => by simp only [hπ.map_add_add]; rfl) z
    (E := fun y => (t ↾ ρ) y = true)
    (fun x hx => (he x).mpr (hij _ (congrFun hx true) (congrFun hx false)))).trans_eq ?_
  norm_num

def credit (d w : ℝ) (A : Prop) : ℝ := w^2 + if A then 8*d*w + 28*d^2 else 0

def account (d : ℝ) (S : Reads ι) (A : Cube ι → Prop) (x : Cube ι) :=
  credit d #(S x) (A x)

theorem credit_step {d w w' : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (inc : w' ≤ w+d) (hit : BoolFn ι)
    (h : 1 ≤ 4 * (unif (Cube ι)).pr fun y => hit y = true) :
    ((unif (Cube ι)).ex fun y => credit d w' (hit y = false)) ≤ credit d w True := by
  let B := 8*d*w' + 28*d^2
  have e (y) : credit d w' (hit y = false) =
      (w'^2+B) - (if hit y = true then 1 else 0)*B := by
    cases hv : hit y <;> simp [credit,hv,B]
  simp only [e,Law.ex_sub,Law.ex_mul_const,Law.ex_const]
  simp only [credit,↓reduceIte]
  rw [Law.pr_eq] at h
  have hB : 0 ≤ B := by unfold B; positivity
  have h' := mul_le_mul_of_nonneg_right h hB
  unfold B at *
  nlinarith only [h',pow_le_pow_left₀ hw' inc 2, mul_le_mul_of_nonneg_left inc hd]

variable {S : Reads ι} {A : Cube ι → Prop} {d : ℝ}

theorem refine_test (hS : Cells S) (hA : Known S A) (hd : 0 ≤ d)
    (t : BoolFn ι) (ht : Simple t) (narrow : #(relevant t) ≤ d) :
    ∃ T : Reads ι, Cells T ∧ (∀ x, S x ⊆ T x) ∧
      (∀ x, A x → ∀ y, Agree (T x) x y → t y = t x) ∧
      Known T (fun x => A x ∧ t x = false) ∧
      (unif (Cube ι)).ex (account d T (fun x => A x ∧ t x = false)) ≤
        (unif (Cube ι)).ex (account d S A) := by
  let can := fun x => ∃ y, (t ↾ fixBits (S x) x) y = true
  let T : Reads ι := fun x => if A x ∧ can x then S x ∪ relevant t else S x
  have inc (x) : S x ⊆ T x := by unfold T; split <;> simp
  have kT : Known S T := by
    intro x y h
    have hcan : can y = can x := by
      have hh := known_fix hS x y h
      dsimp only at hh
      unfold can; rw [hh]
    unfold T
    simp only [hcan,hA x y h,hS x y h]
  have back (x y) (h : Agree (T x) x y) : Agree (S x) x y := fun i hi => h i (inc x hi)
  have decideT (x) (ha : A x) (y) (h : Agree (T x) x y) : t y = t x := by
    by_cases hc : can x
    · exact (dependsOn_relevant t (x := x) (y := y) fun i hi =>
        h i (by simp [T,ha,hc,mem_coe.1 hi])).symm
    · have no (z) (hz : Agree (S x) x z) : t z = false := by
        have eq : (fixBits (S x) x).fill z = z := by
          funext i
          by_cases hi : i ∈ S x
          · simp [Restriction.fill,fixBits,hi,hz i hi]
          · simp [Restriction.fill,fixBits,hi]
        exact Bool.eq_false_iff.mpr fun e => hc ⟨z, by simp [Majority.restrict,eq,e]⟩
      rw [no y (back x y h),no x (fun _ _ => rfl)]
  refine ⟨T,fun x y h => kT x y (back x y h),inc,decideT,?_,?_⟩
  · intro x y h
    dsimp only
    rw [hA x y (back x y h)]
    by_cases ha : A x
    · rw [decideT x ha y h]
    · simp [ha]
  rw [← resample hS (account d T _)]
  refine Law.ex_mono _ fun x => ?_
  have hs (y) := agrees (S x) x y
  simp only [account,kT _ _ (hs _),hA _ _ (hs _)]
  by_cases ha : A x
  · by_cases hc : can x
    · simp only [ha,true_and]
      apply credit_step hd (by positivity) (by positivity) _ (t ↾ fixBits (S x) x) (dense ht _ hc)
      simp only [T,ha,hc,true_and,↓reduceIte]
      exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by push_cast; gcongr)
    · have hf (y) : t ((fixBits (S x) x).fill y) = false := Bool.eq_false_iff.mpr fun e => hc ⟨y,e⟩
      simp [T,ha,hc,hf]
  · simp [T,ha]

def bill (θ : ℝ) (ρ : Restriction ι) (g : BoolFn ι) :=
  if θ < Φ g then Φ (g ↾ ρ) else 0

variable {t : α → BoolFn ι} {l : List α} {θ : ℝ}

theorem scan (c : α → Bool) (hθ : 0 ≤ θ) (ht : ∀ a ∈ l, Simple (t a))
    (hS : Cells S) (hA : Known S A) :
    ∃ T : Reads ι, Cells T ∧ (∀ x, S x ⊆ T x) ∧
      ((unif (Cube ι)).ex fun x => (#(T x) : ℝ)^2) ≤ (unif (Cube ι)).ex (account (4*√θ) S A) ∧
      ∀ x, A x → ∀ f : BoolFn ι, let ρ := fixBits (T x) x
        Φ (decisionList t c l f ↾ ρ) ≤ Φ (f ↾ ρ) + ∑ₗ a ∈ l, bill θ ρ (t a) := by
  induction l generalizing S A with
  | nil =>
    refine ⟨S,hS,fun _ => Subset.rfl,Law.ex_mono _ fun x => ?_,?_⟩
    · unfold account credit
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · simp [decisionList]
  | cons a l ih =>
    have ht' := fun b hb => ht b (List.mem_cons_of_mem a (l := l) hb)
    by_cases big : θ < Φ (t a)
    · obtain ⟨T,hT,inc,bound,ok⟩ := ih ht' hS hA
      refine ⟨T,hT,inc,bound,fun x hx f => ?_⟩
      dsimp only
      rw [decisionList_cons,restrict_gate,List.map_cons,List.sum_cons]
      apply (isMeasure_Φ.gate_le _ _ _).trans
      change Φ (fun y => (t a ↾ _) y == c a) + _ ≤ _
      rw [isMeasure_Φ.beq,bill,if_pos big]
      have h := ok x hx f
      dsimp only at h
      linarith
    have sa := ht a List.mem_cons_self
    have hn : #(relevant (t a)) ≤ 4*√θ := by
      have h := Real.le_sqrt_of_sq_le ((totalInfluence_sq_le_Φ _).trans (le_of_not_gt big))
      linarith [sa.card_relevant_le]
    obtain ⟨M,hM,inc,det,act,pay⟩ := refine_test hS hA (by positivity) (t a) sa hn
    obtain ⟨T,hT,inc',bound,ok⟩ := ih ht' hM act
    refine ⟨T,hT,fun x => (inc x).trans (inc' x),bound.trans pay,fun x hx f => ?_⟩
    dsimp only
    have same (y) : t a ((fixBits (T x) x).fill y) = t a x :=
      det x hx _ fun i hi => agrees _ _ _ i (inc' x hi)
    rw [List.map_cons,List.sum_cons,bill,if_neg big,zero_add]
    cases h : t a x with
    | false =>
      have e : decisionList t c (a::l) f ↾ fixBits (T x) x =
          decisionList t c l f ↾ fixBits (T x) x := by
        funext y; simp only [Majority.restrict,decisionList,same,h,Bool.false_eq_true,↓reduceIte]
      rw [e]; exact ok x ⟨hx,h⟩ f
    | true =>
      have e : decisionList t c (a::l) f ↾ fixBits (T x) x = fun _ => c a := by
        funext y; simp only [Majority.restrict,decisionList,same,h,↓reduceIte]
      rw [e,isMeasure_Φ.const]
      exact add_nonneg (isMeasure_Φ.nonneg _) (List.sum_nonneg (List.forall_mem_map.2 fun b _ => by
        unfold bill; split_ifs; exacts [isMeasure_Φ.nonneg _,le_rfl]))

theorem partition (c : α → Bool) (hθ : 0 ≤ θ) (ht : ∀ a ∈ l, Simple (t a)) :
    ∃ T : Reads ι, Cells T ∧
      ((unif (Cube ι)).ex fun x => (#(T x) : ℝ)^2) ≤ 448*θ ∧
      ∀ f : BoolFn ι, ((unif (Cube ι)).ex fun x =>
        Φ (decisionList t c l f ↾ fixBits (T x) x)) ≤
        ((unif (Cube ι)).ex fun x => Φ (f ↾ fixBits (T x) x)) + ∑ₗ a ∈ l, Φover θ (t a) := by
  obtain ⟨T,hT,_,h,ok⟩ := scan (S := fun _ => ∅) (A := fun _ => True)
    c hθ ht (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨T,hT,h.trans ?_,fun f => (Law.ex_mono _ (fun x => ok x trivial f)).trans ?_⟩
  · apply Law.ex_le_const; intro x
    simp [account,credit,mul_pow,Real.sq_sqrt hθ] <;> linarith
  · rw [Law.ex_add]
    gcongr
    clear ht ok
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,Law.ex_add]
      apply add_le_add _ ih
      by_cases big : θ < Φ (t a)
      · simpa only [bill,Φover,if_pos big] using mean_le hT (t a)
      · simp [bill,Φover,big]

end
end GeneralEdges
