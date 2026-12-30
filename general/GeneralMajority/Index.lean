import GeneralMajority.Moments
import Majority.ParityShrinkage.OneScale

/-! # The first firing index

We need both a second-moment estimate with the exact potential and a
high-moment estimate in terms of formula sizes. The random labeling lemma
from Note 151 works for either estimate. -/

namespace Strong
open Majority Majority.SmallFormulas Majority.TinyTests Complexity Finset
noncomputable section

/- The proof of Lemma 12.2 keeps several intermediate lemmas private.
Resolve their names in the imported environment, leaving the source intact.
The kernel checks the types and proofs at each use. -/
open Lean in
elab "tinyTest%" n:ident : term => do
  let key := mkPrivateNameCore `Majority.DecisionLists.TinyTests (`Majority.TinyTests ++ n.getId)
  Elab.Term.elabTerm (mkIdent key) none

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {t : α → BoolFn ι}
  {l : List α} {p γ : ℝ}

def dc (f : BoolFn ι) := (tinyTest% degreeCost) f
theorem dc_eq (f : BoolFn ι) : dc f = if 1 ≤ degree f then 4^degree f else 0 := rfl

def label (t : α → BoolFn ι) (l : List α) (c : Fin (l.length+1) → Bool) : BoolFn ι :=
  fun x => c (index t l x)

theorem random_labels {B : ℝ} (fixed : ∀ c, ((ℛ ι p).ex fun ρ => dc (label t l c ↾ ρ)) ≤ B) :
    ((ℛ ι p).ex fun ρ => (live (fun a => t a ↾ ρ) l:ℝ)) ≤ 2*B := by
  let ν := unif (Fin (l.length+1) → Bool)
  have point (ρ : Restriction ι) :
      (live (fun a => t a ↾ ρ) l:ℝ) ≤ 2*ν.ex (fun c => dc (label t l c ↾ ρ)) := by
    by_cases h : ∀ x y, index (fun a => t a ↾ ρ) l x = index (fun a => t a ↾ ρ) l y
    · rw [live_eq_zero h,Nat.cast_zero]
      exact mul_nonneg zero_le_two (Law.ex_nonneg _ _ fun _ => by rw [dc_eq]; split <;> positivity)
    push Not at h
    obtain ⟨x,y,h⟩ := h
    exact (Nat.cast_le.mpr (live_le_card_image l)).trans ((tinyTest% card_image_le) h)
  refine (Law.ex_mono _ point).trans ?_
  rw [Law.ex_const_mul,Law.ex_comm]
  exact mul_le_mul_of_nonneg_left (ν.ex_le_const fixed) zero_le_two

theorem rise_moment (r : ℕ) (hr : r ≠ 0) (l : List α) (x : ι → Bool) :
    (#{i | index t l x < index t l (flipAt i x)}:ℝ)^r ≤ ∑ₗ a ∈ l, (sensitivity (t a) x:ℝ)^r := by
  have lift {U V : Finset ι} (h : U ⊆ V) : (#U:ℝ)^r ≤ (#V:ℝ)^r := by gcongr
  induction l with
  | nil => simp [index,hr]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    cases hx : t a x
    · apply le_add_of_nonneg_of_le (by positivity)
      refine (lift ?_).trans ih
      intro i
      cases e : t a (flipAt i x) <;> simp [index_cons,hx,e]
    · apply le_add_of_le_of_nonneg _ (List.sum_nonneg (List.forall_mem_map.mpr fun _ _ => by positivity))
      apply lift
      intro i
      cases e : t a (flipAt i x) <;> simp [index_cons,hx,e]

theorem label_moment (r : ℕ) (hr : r ≠ 0) (c : Fin (l.length+1) → Bool) :
    totalInfluence (label t l c)^r ≤
      (2:ℝ)^r * ∑ₗ a ∈ l, (unif (ι → Bool)).ex fun x => (sensitivity (t a) x:ℝ)^r := by
  let rise (x) := (#{i | index t l x < index t l (flipAt i x)} : ℝ)
  have edge : totalInfluence (label t l c) ≤ 2*(unif (ι → Bool)).ex rise := by
    simp only [totalInfluence,label,rise,sensitivity_eq_sum,← sum_boole,Law.ex_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [two_mul]
    conv_rhs => enter [2]; rw [← ex_flipAt i]
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    rw [flipAt_flipAt]
    have aux (P Q : Prop) [Decidable P] [Decidable Q] : (if P then 1 else 0 : ℝ) ≤ 1 + if Q then 1 else 0 := by
      split_ifs <;> norm_num
    rcases lt_trichotomy (index t l x) (index t l (flipAt i x)) with h|h|h
    · rw [if_pos h]; apply aux
    · simp [h]
    · rw [if_pos h,add_comm]; apply aux
  apply (pow_le_pow_left₀ (totalInfluence_nonneg _) edge r).trans
  rw [mul_pow,← ex_listSum]
  exact mul_le_mul_of_nonneg_left ((Law.jensen_pow _ (X := rise) (fun _ _ => Nat.cast_nonneg _) r).trans
    (Law.ex_mono _ (rise_moment r hr l))) (by positivity)

theorem label_sq (t : α → BoolFn ι) (l : List α) (c : Fin (l.length+1) → Bool) :
    totalInfluence (label t l c)^2 ≤ 4 * ∑ₗ a ∈ l, Φ (t a) := by
  have h := label_moment (t := t) (l := l) 2 two_ne_zero c
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left (List.sum_le_sum fun a _ => ex_sensitivity_sq_le_Φ _) (by norm_num))

theorem label_high {k : ℕ} (hk : 0 < k) (t : α → BoolFn ι) (l : List α)
    (c : Fin (l.length+1) → Bool) (p : ℝ) :
    (p * totalInfluence (label t l c))^(2*k) ≤
      2*(2*C (2*k))^(2*k) * ∑ₗ a ∈ l, (p^2 * L (t a))^k := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (label_moment (t := t) (l := l) (2*k) (by omega) c)
    (by rw [pow_mul]; positivity : 0 ≤ p^(2*k))).trans
  simp only [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a _
  have h := sensitivity_moment k hk (t a)
  calc _ ≤ p^(2*k) * (2^(2*k) * (2*C (2*k)^(2*k)*(L (t a):ℝ)^k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by rw [pow_mul]; positivity)
    _ = _ := by rw [pow_mul p,mul_pow,mul_pow]; ring

end
end Strong
