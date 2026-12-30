import ExplicitMajority.Threshold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange

/-!
# Third ranks from ternary labels

Friedman's formula for the third rank `[weight x ≥ 3]` (manuscript, section "Small rank
formulas", paragraph "Third ranks from ternary labels"). Label the inputs `Fin n` by words `lab i : Fin ℓ → Fin 3` such that any
three distinct inputs have three distinct symbols in some coordinate (`Trifferent`). For each
coordinate `c`, take the AND over the three symbols `s` of the OR of the inputs whose label has
symbol `s` at `c`; then take the OR of these terms over the coordinates. Three true inputs give a
coordinate where all three symbol classes contain a true input, and conversely a true term needs
true inputs in three disjoint classes. The formula has `n ℓ` leaves.

For eight inputs, label input `i` by the point `(i / 3, i % 3)` of `𝔽₃²` (all points but
`(2, 2)`) and use the four linear forms `x, y, x + y, x - y`. A nonzero difference of two points
is killed by exactly one of the forms, so on any three points some form takes three distinct
values. This gives the 32-leaf third rank `rank3of8`.

The formalization plan suggests checking `rank3of8` on all 256 assignments. Instead,
`eval_ternaryThirdRank` proves the construction correct for every trifferent labelling, and
`decide` checks that the eight labels are trifferent (all 512 ordered triples). The statement
`rank3of8_correct` still quantifies over every assignment `x : Fin 8 → Bool`. The paper's six- and
sixteen-input labellings are `sixLabels` and `kurzLabels` in `Digits/SmallRanks.lean`, where the
same theorem gives the third ranks of `rank6` and `rank16`.
-/

namespace ExplicitMajority

open Formula

/-- The inputs whose label has symbol `s` in coordinate `c`, in increasing order. -/
def symbolClass {n ℓ : ℕ} (lab : Fin n → Fin ℓ → Fin 3) (c : Fin ℓ) (s : Fin 3) :
    List (Fin n) :=
  (List.finRange n).filter fun i => lab i c = s

/-- Friedman's third-rank formula for the ternary labelling `lab`: the OR over coordinates `c`
of the AND over symbols `s` of the OR of the inputs in `symbolClass lab c s`. -/
def ternaryThirdRank {n ℓ : ℕ} (lab : Fin n → Fin ℓ → Fin 3) : Formula (Fin n) :=
  bigOr ((List.finRange ℓ).map fun c =>
    bigAnd ((List.finRange 3).map fun s => bigOr ((symbolClass lab c s).map .var)))

/-- Any three distinct inputs have pairwise distinct symbols in some coordinate. -/
def Trifferent {n ℓ : ℕ} (lab : Fin n → Fin ℓ → Fin 3) : Prop :=
  ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
    ∃ c, lab i c ≠ lab j c ∧ lab i c ≠ lab k c ∧ lab j c ≠ lab k c

theorem eval_ternaryThirdRank_eq_true {n ℓ : ℕ} (lab : Fin n → Fin ℓ → Fin 3)
    (x : Fin n → Bool) :
    (ternaryThirdRank lab).eval x = true ↔ ∃ c, ∀ s, ∃ i, lab i c = s ∧ x i = true := by
  simp [ternaryThirdRank, symbolClass]

/-- **Correctness of the ternary-label third rank.** -/
theorem eval_ternaryThirdRank {n ℓ : ℕ} (lab : Fin n → Fin ℓ → Fin 3) (hlab : Trifferent lab)
    (x : Fin n → Bool) : (ternaryThirdRank lab).eval x = decide (3 ≤ weight x) := by
  rw [Bool.eq_iff_iff, eval_ternaryThirdRank_eq_true, decide_eq_true_iff]
  have hw : 3 ≤ weight x ↔ 2 < (Finset.univ.filter fun i => x i = true).card := Iff.rfl
  rw [hw, Finset.two_lt_card_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨i₀, h₀, hx₀⟩ := hc 0
    obtain ⟨i₁, h₁, hx₁⟩ := hc 1
    obtain ⟨i₂, h₂, hx₂⟩ := hc 2
    refine ⟨i₀, i₁, i₂, by simpa using hx₀, by simpa using hx₁, by simpa using hx₂, ?_, ?_, ?_⟩
    · rintro rfl
      rw [h₀] at h₁
      exact absurd h₁ (by decide)
    · rintro rfl
      rw [h₀] at h₂
      exact absurd h₂ (by decide)
    · rintro rfl
      rw [h₁] at h₂
      exact absurd h₂ (by decide)
  · rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩
    obtain ⟨c, h₁, h₂, h₃⟩ := hlab a b d hab had hbd
    refine ⟨c, fun s => ?_⟩
    have cover : ∀ p q r s : Fin 3, p ≠ q → p ≠ r → q ≠ r → s = p ∨ s = q ∨ s = r := by
      decide
    rcases cover _ _ _ s h₁ h₂ h₃ with rfl | rfl | rfl
    · exact ⟨a, rfl, by simpa using ha⟩
    · exact ⟨b, rfl, by simpa using hb⟩
    · exact ⟨d, rfl, by simpa using hd⟩

/-- The three symbol classes of one coordinate partition the inputs. -/
theorem sum_length_filter_fin3 {β : Type*} (g : β → Fin 3) (l : List β) :
    ((List.finRange 3).map fun s => (l.filter fun i => g i = s).length).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : ∀ s : Fin 3, ((a :: l).filter fun i => g i = s).length
        = (l.filter fun i => g i = s).length + if g a = s then 1 else 0 := by
      intro s
      by_cases hs : g a = s <;> simp [hs]
    have key : ∀ t : Fin 3, ((List.finRange 3).map fun s => if t = s then 1 else 0).sum = 1 := by
      decide
    simp only [h, List.sum_map_add, ih, List.length_cons, key]

theorem leaves_ternaryThirdRank {n ℓ : ℕ} (lab : Fin n → Fin ℓ → Fin 3) :
    (ternaryThirdRank lab).leaves = n * ℓ := by
  have hc : ∀ c : Fin ℓ,
      ((List.finRange 3).map fun s => (symbolClass lab c s).length).sum = n := by
    intro c
    simpa [symbolClass] using sum_length_filter_fin3 (fun i => lab i c) (List.finRange n)
  simp [ternaryThirdRank, Function.comp_def, hc, Nat.mul_comm]

/-! ### Eight inputs -/

/-- Input `i` of the eight-input third rank is the point `(i / 3, i % 3)` of `𝔽₃²`: these are
all points except `(2, 2)`. -/
def eightPoint (i : Fin 8) : Fin 3 × Fin 3 :=
  (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, by omega⟩)

/-- The four linear forms `x`, `y`, `x + y` and `x - y` on `𝔽₃²` (arithmetic in `Fin 3` is
modulo 3). -/
def fourForms (p : Fin 3 × Fin 3) : Fin 4 → Fin 3 :=
  ![p.1, p.2, p.1 + p.2, p.1 - p.2]

/-- The labels of the eight inputs: the values of the four forms at their points. -/
def eightLabels (i : Fin 8) : Fin 4 → Fin 3 := fourForms (eightPoint i)

theorem trifferent_eightLabels : Trifferent eightLabels := by
  unfold Trifferent
  decide

/-- The third rank of eight inputs (Friedman's construction with the four forms). -/
def rank3of8 : Formula (Fin 8) := ternaryThirdRank eightLabels

/-- `rank3of8` accepts exactly the inputs with at least three true bits. -/
theorem rank3of8_correct (x : Fin 8 → Bool) : rank3of8.eval x = decide (3 ≤ weight x) :=
  eval_ternaryThirdRank eightLabels trifferent_eightLabels x

/-- `rank3of8` has 32 variable leaves. -/
theorem rank3of8_leaves : rank3of8.leaves = 32 :=
  leaves_ternaryThirdRank eightLabels

end ExplicitMajority
