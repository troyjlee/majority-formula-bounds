import Majority.DecisionLists.SimpleTests
import GeneralMajority.Edges

/-! # Averaging inside an adaptive subcube partition

A partition is represented by the coordinates read at each input. Swapping the
unread coordinates of two independent points gives an involution. This lets
us use the usual Φ of a restricted function for all internal faces. -/

namespace GeneralEdges
open Complexity Majority Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Reads (ι : Type) := (ι → Bool) → Finset ι

def Agree (s : Finset ι) (x y : Cube ι) := ∀ i ∈ s, x i = y i
def Known {β : Type} (S : Reads ι) (f : Cube ι → β) :=
  ∀ x y, Agree (S x) x y → f y = f x
abbrev Cells (S : Reads ι) := Known S S

def fixBits (s : Finset ι) (x : Cube ι) : Restriction ι :=
  fun i => if i ∈ s then some (x i) else none
def mask (S : Reads ι) : Mask ι := fun x i => decide (i ∈ S x)

variable {S : Reads ι}

theorem agrees (s : Finset ι) (x y : Cube ι) : Agree s x ((fixBits s x).fill y) := by
  intro i hi
  simp [Restriction.fill,fixBits,hi]

theorem known_fix (hS : Cells S) : Known S (fun x => fixBits (S x) x) := by
  intro x y h
  dsimp only
  rw [hS x y h]
  funext i
  by_cases hi : i ∈ S x
  · simp [fixBits,hi,h i hi]
  · simp [fixBits,hi]

theorem stable (hS : Cells S) : Stable (mask S) := by
  intro x i hi
  have h : i ∉ S x := by simpa [mask] using hi
  unfold mask
  rw [hS x _ (fun j hj => by
    have : j ≠ i := by rintro rfl; contradiction
    simp [turn,this])]

theorem weight (S : Reads ι) (x : Cube ι) : w (mask S) x = (#(S x) : ℝ) := by
  simp [w,ask,mask]

theorem resample (hS : Cells S) (f : Cube ι → ℝ) :
    ((unif (Cube ι)).ex fun x => (unif (Cube ι)).ex fun y => f ((fixBits (S x) x).fill y)) =
      (unif (Cube ι)).ex f := by
  let swapFree : Cube ι × Cube ι → Cube ι × Cube ι :=
    fun p => ((fixBits (S p.1) p.1).fill p.2, (fixBits (S p.1) p.2).fill p.1)
  have hinv : Function.Involutive swapFree := by
    rintro ⟨x,y⟩
    dsimp [swapFree]
    rw [hS x _ (agrees _ _ _)]
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S x <;>
      simp [Restriction.fill,fixBits,hi]
  have h := ex_unif_equiv (⟨swapFree,swapFree,hinv,hinv⟩ : Cube ι × Cube ι ≃ _) (fun p => f p.1)
  rw [ex_unif_pair,ex_unif_pair] at h
  simp only [Law.ex_const] at h
  exact h

def raw (f : BoolFn ι) (x : Cube ι) (i j : ι) : ℝ := secondDifference f i j x

theorem mean_inside (hS : Cells S) (f : BoolFn ι) :
    ((unif (Cube ι)).ex fun x => Φ (f ↾ fixBits (S x) x)) =
      (total3 fun x i j => inside (mask S) x i j * raw f x i j) / 2 / Fintype.card (Cube ι) := by
  let g := fun x => (∑ i, ∑ j, inside (mask S) x i j * raw f x i j) / 2
  trans (unif (Cube ι)).ex g
  · rw [← resample hS g]
    refine Law.ex_congr _ fun x => ?_
    simp only [Φ,g,div_eq_mul_inv,← Law.ex_mul_const]
    refine Law.ex_congr _ fun y => congrArg (· * (2:ℝ)⁻¹) ?_
    simp only [inside,free,mask,hS x _ (agrees (S x) x y)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Slack.secondDifference_restrict]
    by_cases hi : i ∈ S x <;> by_cases hj : j ∈ S x <;>
      simp [insert_subset_iff,mem_free,fixBits,hi,hj,inside,free,mask,raw]
  · rw [ex_unif]
    exact congrArg (· / (Fintype.card (Cube ι) : ℝ)) (sum_div ..).symm

theorem mean_le (hS : Cells S) (f : BoolFn ι) :
    ((unif (Cube ι)).ex fun x => Φ (f ↾ fixBits (S x) x)) ≤ Φ f := by
  rw [mean_inside hS,Φ,ex_unif,div_right_comm]
  gcongr
  apply total3_le (H := raw f)
  intro x i j
  unfold inside free raw
  split_ifs <;> simp

theorem cost_raw (P : Data ι) (g : State → Bool) : cost P g = raw (g ∘ P) := by
  funext x i j
  unfold cost raw secondDifference face
  conv_rhs => rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs]
  rfl

theorem norm_inside (hS : Cells S) (P : Data ι) (g : State → Bool) :
    interior (mask S) P g = (Fintype.card (Cube ι) : ℝ) *
      (unif (Cube ι)).ex fun x => Φ ((g ∘ P) ↾ fixBits (S x) x) := by
  rw [mean_inside hS, mul_div_cancel₀ _ (by positivity),interior,cost_raw]

theorem norm_full (P : Data ι) (g : State → Bool) :
    phi P g = (Fintype.card (Cube ι) : ℝ) * Φ (g ∘ P) := by
  rw [phi,cost_raw,Φ,ex_unif,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
  rfl

end
end GeneralEdges
