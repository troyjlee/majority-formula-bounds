import ExplicitMajority.Return.Price

/-!
# The return lemma for the 64-output digit

The plan: "Prove the two-stop return lemma for an abstract digit before instantiating it with the
verified 64-output operation." The verified operation `digit64` acts on the two halves
`Fin 32 ⊕ Fin 32`; `digit64Fin` is the same operation on `Fin 64` (`DigitOp.congr` transports a
digit operation along an equivalence of the slots). Its outputs cost the vector `digit64Costs`
(`leaves_digit64Fin`) and carry the weights `digit64Weights` (`d_digit64Fin`). The return lemma
then holds for it: the error bounds (`error_band_digit64`, `error_indiv_digit64`) and the cost
bound with the leaf counts of the 64 outputs (`totalCost_bestRots_le_digit64`).
-/

namespace ExplicitMajority

open Formula

/-- Transport a digit operation along an equivalence of its inputs. -/
def DigitOp.congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (D : DigitOp α) :
    DigitOp β where
  outs := D.outs.map (Formula.rename e)
  ds := D.ds
  length_outs := by rw [List.length_map, D.length_outs, Fintype.card_congr e]
  length_ds := by rw [List.length_map, D.length_ds]
  one_le_ds := D.one_le_ds
  conserve := fun x => by
    have h := D.conserve (x ∘ e)
    rw [wt_comp_equiv] at h
    rw [← h, List.map_map]
    congr 2
    funext f
    rw [Function.comp_apply, eval_rename]
    rfl
  square := fun x => by
    have h := D.square (x ∘ e)
    rw [wt_comp_equiv] at h
    refine le_of_eq_of_le ?_ h
    rw [List.zipWith_map_left]
    congr 2
    funext f d
    rw [eval_rename]
    rfl

theorem getD_map' {α κ : Type*} (l : List α) (g : α → κ) (n : ℕ) (d : α) :
    (l.map g).getD n (g d) = g (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

/-- The 64-output digit operation on `Fin 64` (the first 32 slots are the first half). -/
def digit64Fin : DigitOp (Fin 64) := digit64.congr finSumFinEquiv

/-- Output `j` of `digit64Fin` has `digit64Costs[j]` leaves. -/
theorem leaves_digit64Fin (j : Fin 64) : (digit64Fin.f j).leaves = digit64Costs.getD j 0 := by
  have h : digit64Fin.outs.map Formula.leaves = digit64Costs := by
    rw [← leaves_digit64]
    simp only [digit64Fin, DigitOp.congr, digit64, List.map_map]
    exact List.map_congr_left fun f _ => leaves_rename _ f
  rw [DigitOp.f, ← h]
  exact (getD_map' _ _ _ _).symm

/-- Output `j` of `digit64Fin` has the weight `digit64Weights[j]`. -/
theorem d_digit64Fin (j : Fin 64) : digit64Fin.d j = digit64Weights.getD j 0 := rfl

theorem wordMult_digit64Fin (h : Fin 64 → ℕ) :
    wordMult digit64Fin h = ∏ j : Fin 64, ((digit64Costs.getD j 0 : ℚ) / 64) ^ h j := by
  simp only [wordMult, leaves_digit64Fin]
  norm_num

/-- **The error of a rank band, for the 64-output digit.** -/
theorem error_band_digit64 {ι : Type*} [Fintype ι] (A : ℚ) (hA : 1 ≤ A) (S : ℕ)
    (rots : Fin S → Fin 64) (x : ι → Pos 64 S → Bool) (t : ℕ) (h : Fin 64 → ℕ) {ρ : ℕ}
    (hρ : 1 ≤ ρ) :
    ((typeNodes (returnNodes digit64Fin A S rots 0 0 fun u => .var u) t h true).length * ρ : ℚ) *
        ∑ b, ((((typeNodes (returnNodes digit64Fin A S rots 0 0 fun u => .var u) t h true).map
          fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ) ≤
      max 1 (t : ℚ) * A * ∑ b, (wt (x b) : ℚ) ^ 2 :=
  error_band digit64Fin A hA S rots x t h hρ

/-- **The error of the individual outputs, for the 64-output digit.** -/
theorem error_indiv_digit64 {ι : Type*} [Fintype ι] (A : ℚ) (hA : 1 ≤ A) (S : ℕ)
    (rots : Fin S → Fin 64) (x : ι → Pos 64 S → Bool) (t : ℕ) (h : Fin 64 → ℕ) :
    ((typeNodes (returnNodes digit64Fin A S rots 0 0 fun u => .var u) t h false).length *
          (64 : ℚ) ^ (S - t)) *
        ∑ b, ((((typeNodes (returnNodes digit64Fin A S rots 0 0 fun u => .var u) t h false).map
          fun n => n.marks (x b)).sum : ℕ) : ℚ) ≤
      A * ∑ b, (wt (x b) : ℚ) ^ 2 := by
  exact_mod_cast error_indiv digit64Fin A hA S rots x t h

/-- **The cost of a returned block, for the 64-output digit**, with the leaf counts
`digit64Costs` of its outputs (`m_j = digit64Costs[j] / 64`). -/
theorem totalCost_bestRots_le_digit64 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : ℚ) (S : ℕ) (c : Pos 64 S → ℕ),
    (totalCost digit64Fin A S c (bestRots digit64Fin A S c) : ℝ) ≤
      ((returnShapes digit64Fin.d A S 0 0).map fun τ =>
        (∏ j : Fin 64, ((digit64Costs.getD j 0 : ℝ) / 64) ^ τ.2.1 j) *
          if τ.2.2.1 then C₀ * ((64 ^ τ.2.2.2 : ℕ) : ℝ) ^ γ *
            Real.log (2 * ((64 ^ τ.2.2.2 : ℕ) : ℝ)) ^ 2 else 1).sum * ∑ u, (c u : ℝ) := by
  obtain ⟨C₀, hC₀, h⟩ := totalCost_bestRots_le
  refine ⟨C₀, hC₀, fun A S c => ?_⟩
  have := h digit64Fin A S c
  simp only [wordMult_digit64Fin, Rat.cast_prod, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat] at this
  exact this

end ExplicitMajority
