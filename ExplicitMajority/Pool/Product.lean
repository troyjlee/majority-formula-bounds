import ExplicitMajority.Pool.Blocks

/-!
# Per-type products for the two stopping rules

The factor relating output positions to lists is exposed as an integer
inequality. All mixer constants and the factor max(1,t) are explicit.
-/

namespace ExplicitMajority.Pool

open Finset Mixer

namespace Block

variable {q s : ℕ} [NeZero q] {β ι : Type} [Fintype β] [Fintype ι]

def nodes (D : DigitOp (Fin q)) (A : ℚ) (rots : Fin s → Fin q) (t : ℕ)
    (h : Fin q → ℕ) (b : Bool) :=
  typeNodes (returnNodes D A s rots 0 0 fun u => .var u) t h b

def positions (D : DigitOp (Fin q)) (A : ℚ) (rots : Fin s → Fin q) (t : ℕ)
    (h : Fin q → ℕ) (b : Bool) (ρ : ℕ) :=
  (nodes D A rots t h b).length * (if b then ρ else q^(s-t))

def output (D : DigitOp (Fin q)) (A : ℚ) (rots : Fin s → Fin q) (t : ℕ)
    (h : Fin q → ℕ) (b : Bool) (ρ : ℕ) (x : β → Pos q s → Bool) :=
  ∑ j, ((nodes D A rots t h b).map fun n =>
    if b then bandMarks n ρ (x j) else n.marks (x j)).sum

theorem error (D : DigitOp (Fin q)) (A : ℚ) (hA : 1 ≤ A) (rots : Fin s → Fin q)
    (t : ℕ) (h : Fin q → ℕ) (b : Bool) {ρ : ℕ} (hρ : 1 ≤ ρ) (x : β → Pos q s → Bool) :
    (positions D A rots t h b ρ:ℝ) * (output D A rots t h b ρ x:ℝ) ≤
      max 1 (t:ℝ) * (A:ℝ) * ∑ j, (wt (x j):ℝ)^2 := by
  cases b
  · have hq := (Rat.cast_le (K := ℝ)).mpr (error_indiv D A hA s rots x t h)
    push_cast at hq
    refine le_trans ?_ ((show (A:ℝ) * ∑ j, (wt (x j):ℝ)^2 ≤ _ from
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ A)
        (le_max_left (1:ℝ) (t:ℝ))) (by positivity)))
    simpa [positions, output, nodes, Function.comp_def] using hq
  · have hq := (Rat.cast_le (K := ℝ)).mpr (error_band D A hA s rots x t h hρ)
    push_cast at hq
    simpa [positions, output, nodes, Function.comp_def] using hq

theorem product_bound {r : ℕ} (σ : Global.Reader.Graph r) (hr : 0 < r) (hs : Spectral σ)
    (x : ι → Fin r → Fin (q^s) → Bool) (a : ι → Fin r → ℕ) (ha : ∀ b j, a b j ≤ q^s)
    (hx : ∀ b j i, x b j i = decide (i.val < a b j))
    {μ : ℝ} (hm : ∀ b, ((∑ j, a b j:ℕ):ℝ)/r ≤ μ)
    (D : DigitOp (Fin q)) (A : ℚ) (hA : 1 ≤ A) (rots : Fin s → Fin q)
    (t : ℕ) (h : Fin q → ℕ) (b : Bool) {ρ : ℕ} (hρ : 1 ≤ ρ)
    {M M₀ : ℕ} (hl : q^s * M ≤ M₀ * positions D A rots t h b ρ) :
    ((q^s * M:ℕ):ℝ) * output D A rots t h b ρ (blocks σ x) ≤
      M₀ * (max 1 (t:ℝ) * (A:ℝ)) * ((mixPrice (q^s)+μ) * (∑ k, ∑ j, a k j:ℕ)) := by
  have he := error D A hA rots t h b hρ (blocks σ x)
  have hv := blocks_moment (q := q) (s := s) σ hr hs x a ha hx hm
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_mul M₀, mul_assoc, mul_assoc (M₀:ℝ)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hv
    (by positivity))) (Nat.cast_nonneg _)

end Block
end ExplicitMajority.Pool
