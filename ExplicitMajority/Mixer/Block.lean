import ExplicitMajority.Mixer.Nonbacktracking

/-!
# The aligned-block estimate (walk-block)

Manuscript, §3.3, equation (walk-block): for every aligned block `I` of `2^h` row indices, the
row permutations `P_i` satisfy `‖Σ_{i∈I} P_i |_{1⊥}‖ ≤ 6(h+1)2^{h/2}`. The block's rows share
their high digits, which fix a prefix walk and its last color `c` (`rowPerm_factor`); the
remaining digits run over all suffix walks after `c`, whose sum is `E_h^c` on the vertices
(`suffixOp_emb`). The prefix only relabels the columns, which preserves the norm.

Vectors on the columns are functions `Fin w → ℝ`; `push π g` is the pushforward
`k ↦ g(π⁻¹ k)`, so that `Σ_{i∈I} push (P_i) 1_V` counts, for each column `k`, the pairs
`(i, j)` with `j ∈ V` and `P_i j = k`. `emb sd g` places `g` on side `sd` of the vertices.

* `walk_block`: the squared form `‖Σ_{b<2^h} push(rowPerm σ s (a 2^h + b)) f‖² ≤
  36(h+1)² 2^h ‖f‖²` for `h ≤ s`, every `a` and every `f` of sum zero.
* `walk_block_inv`: the same for the inverse row permutations, whose block sum is the transpose.
-/

namespace ExplicitMajority

namespace Mixer

open Finset

variable {w : ℕ} (σ : Fin 3 → Equiv.Perm (Fin w))

/-- The pushforward `k ↦ g(π⁻¹ k)` of a vector on the columns. -/
def push (π : Equiv.Perm (Fin w)) (g : Fin w → ℝ) : Fin w → ℝ := fun k => g (π.symm k)

/-- A vector on the columns placed on side `sd` of the vertices (zero on the other side). -/
def emb (sd : Bool) (g : Fin w → ℝ) : Bool × Fin w → ℝ := fun v => if v.1 = sd then g v.2 else 0

theorem push_trans (P Q : Equiv.Perm (Fin w)) (g : Fin w → ℝ) :
    push (P.trans Q) g = push Q (push P g) := rfl

@[simp] theorem push_one (g : Fin w → ℝ) : push 1 g = g := rfl

theorem sum_push (π : Equiv.Perm (Fin w)) (g : Fin w → ℝ) : ∑ k, push π g k = ∑ k, g k :=
  Equiv.sum_comp π.symm g

theorem sum_sq_push (π : Equiv.Perm (Fin w)) (g : Fin w → ℝ) :
    ∑ k, push π g k ^ 2 = ∑ k, g k ^ 2 :=
  Equiv.sum_comp π.symm fun k => g k ^ 2

theorem push_sum {ι : Type*} (π : Equiv.Perm (Fin w)) (s : Finset ι) (g : ι → Fin w → ℝ) :
    push π (∑ i ∈ s, g i) = ∑ i ∈ s, push π (g i) := by
  funext k; simp [push, Finset.sum_apply]

theorem emb_sum {ι : Type*} (sd : Bool) (s : Finset ι) (g : ι → Fin w → ℝ) :
    emb sd (∑ i ∈ s, g i) = ∑ i ∈ s, emb sd (g i) := by
  funext v
  by_cases h : v.1 = sd <;> simp [emb, h, Finset.sum_apply]

theorem sum_sq_emb (sd : Bool) (g : Fin w → ℝ) : ∑ v, emb sd g v ^ 2 = ∑ k, g k ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases sd <;> simp [emb]

theorem centered_emb (sd : Bool) (g : Fin w → ℝ) (hg : ∑ k, g k = 0) : Centered (emb sd g) := by
  constructor <;> cases sd <;> simp [emb, hg]

theorem mAct_emb (c : Fin 3) (sd : Bool) (g : Fin w → ℝ) :
    mAct σ c (emb sd g) = emb (!sd) (push (stepL σ sd c) g) := by
  funext v
  rcases v with ⟨b, k⟩
  cases sd <;> cases b <;> simp [emb, push, stepL]

/-- **The suffix walks are `E_h^c`.** On a vector placed on side `sd`, `E_h^c` is the sum of the
pushforwards by the `2^h` suffix walks after color `c`, read on the side reached after `h`
steps. -/
theorem suffixOp_emb (c : Fin 3) (h : ℕ) (sd : Bool) (g : Fin w → ℝ) :
    suffixOp σ c h (emb sd g) =
      emb (sd ^^ h.bodd) (∑ b ∈ range (2 ^ h), push (walkL σ sd c h b) g) := by
  induction h generalizing c sd g with
  | zero => simp
  | succ h ih =>
    rw [suffixOp_succ]
    simp only [mAct_emb, ih]
    rw [← emb_sum]
    have hside : (!sd ^^ h.bodd) = (sd ^^ (h + 1).bodd) := by
      cases sd <;> simp [Nat.bodd_succ]
    rw [hside]
    congr 1
    rw [pow_succ, mul_two, sum_range_add, Fintype.sum_bool, add_comm]
    congr 1
    · refine sum_congr rfl fun b hb => ?_
      rw [walkL_succ, push_trans, Nat.testBit_lt_two_pow (mem_range.mp hb)]
    · refine sum_congr rfl fun b hb => ?_
      have hb' := mem_range.mp hb
      rw [walkL_succ, push_trans, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hb',
        Bool.not_false]
      congr 1
      exact (walkL_congr σ (fun k hk => Nat.testBit_two_pow_add_gt hk b) _ _).symm

/-- The block sum as a vector. -/
theorem blockSum_eq (n h a : ℕ) (f : Fin w → ℝ) :
    (fun k => ∑ b ∈ range (2 ^ h), f ((rowPerm σ (n + h) (a * 2 ^ h + b)).symm k)) =
      ∑ b ∈ range (2 ^ h), push (walkL σ n.bodd (lastColor 0 n a) h b)
        (push (rowPerm σ n a) f) := by
  funext k
  rw [Finset.sum_apply]
  refine sum_congr rfl fun b hb => ?_
  rw [rowPerm_factor σ n h a b (mem_range.mp hb)]
  rfl

/-- **The aligned-block estimate** (walk-block), squared: for an aligned block of `2^h` rows
(`h ≤ s`) and every vector `f` of sum zero on the columns,
`‖Σ_{b<2^h} push(P_{a 2^h + b}) f‖² ≤ 36 (h+1)² 2^h ‖f‖²`. -/
theorem walk_block (hσ : Spectral σ) {s h : ℕ} (hhs : h ≤ s) (a : ℕ) (f : Fin w → ℝ)
    (hf : ∑ k, f k = 0) :
    ∑ k, (∑ b ∈ range (2 ^ h), f ((rowPerm σ s (a * 2 ^ h + b)).symm k)) ^ 2 ≤
      36 * (h + 1) ^ 2 * 2 ^ h * ∑ k, f k ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + h := ⟨s - h, by omega⟩
  set g := push (rowPerm σ n a) f with hg
  have hg0 : ∑ k, g k = 0 := by rw [hg, sum_push, hf]
  have key := suffixOp_norm_le σ hσ (lastColor 0 n a) h (centered_emb n.bodd g hg0)
  rw [suffixOp_emb, sum_sq_emb, sum_sq_emb, hg, sum_sq_push] at key
  have hL : ∑ k, (∑ b ∈ range (2 ^ h), f ((rowPerm σ (n + h) (a * 2 ^ h + b)).symm k)) ^ 2 =
      ∑ k, (∑ b ∈ range (2 ^ h), push (walkL σ n.bodd (lastColor 0 n a) h b)
        (push (rowPerm σ n a) f)) k ^ 2 := by
    rw [← blockSum_eq]
  rw [hL]
  set X := ∑ k, (∑ b ∈ range (2 ^ h), push (walkL σ n.bodd (lastColor 0 n a) h b)
        (push (rowPerm σ n a) f)) k ^ 2 with hX
  have hX0 : 0 ≤ X := sum_sq_nonneg _
  have hY0 : 0 ≤ ∑ k, f k ^ 2 := sum_sq_nonneg _
  have hc : 0 ≤ 6 * ((h : ℝ) + 1) * √2 ^ h := by positivity
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2
  rw [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt hY0] at hsq
  have e : (6 * ((h : ℝ) + 1) * √2 ^ h) ^ 2 = 36 * ((h : ℝ) + 1) ^ 2 * 2 ^ h := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul, Real.sq_sqrt (by norm_num)]
    ring
  rw [e] at hsq
  exact hsq

/-- **The aligned-block estimate for the inverse row permutations**: the same bound for
`Σ_{b<2^h} f ∘ P_{a 2^h + b}`, the transpose of the block sum. -/
theorem walk_block_inv (hσ : Spectral σ) {s h : ℕ} (hhs : h ≤ s) (a : ℕ) (f : Fin w → ℝ)
    (hf : ∑ k, f k = 0) :
    ∑ k, (∑ b ∈ range (2 ^ h), f (rowPerm σ s (a * 2 ^ h + b) k)) ^ 2 ≤
      36 * (h + 1) ^ 2 * 2 ^ h * ∑ k, f k ^ 2 := by
  refine adjoint_bound (fun f k => ∑ b ∈ range (2 ^ h), f ((rowPerm σ s (a * 2 ^ h + b)).symm k))
    (fun g k => ∑ b ∈ range (2 ^ h), g (rowPerm σ s (a * 2 ^ h + b) k)) (by positivity)
    ?_ ?_ (fun f hf => walk_block σ hσ hhs a f hf) f hf
  · intro f g
    simp only [sum_mul, mul_sum]
    rw [sum_comm, sum_comm (s := univ) (f := fun k b => f k * g (rowPerm σ s (a * 2 ^ h + b) k))]
    refine sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (rowPerm σ s (a * 2 ^ h + b))]
    simp only [Equiv.symm_apply_apply]
  · intro g hg
    rw [sum_comm]
    simp only [Equiv.sum_comp (rowPerm σ s _) g, hg, sum_const_zero]

end Mixer

end ExplicitMajority
