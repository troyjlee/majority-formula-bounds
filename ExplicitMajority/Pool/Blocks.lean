import ExplicitMajority.Pool.Fine
import ExplicitMajority.Return.Error

/-!
# Second moment of the blocks entering the digit return procedure

The common shuffle is independent of the data. Uncentering its variance
costs exactly mass times mean. Apply this separately to every block
before summing across the family.
-/

namespace ExplicitMajority.Pool

open Finset Mixer

variable {r q s : ℕ} {ι : Type} [Fintype ι]

theorem uncenter (hr : 0 < r) {y : Fin r → ℕ} {m : ℕ} (hs : ∑ j, y j = m) :
    (∑ j, (y j:ℝ)^2) = variation y m + (m:ℝ) / r * m := by
  have he := change_center hs 0
  simp only [sub_zero] at he
  rw [he]
  have h : (r:ℝ) ≠ 0 := by positivity
  field_simp

def mixedBlock (σ : Global.Reader.Graph r) (x : Fin r → Fin (q^s) → Bool)
    (k : Fin r) (u : Pos q s) :=
  let i := finFunctionFinEquiv u
  x ((rowPerm σ (Nat.clog 2 (q^s)) i.val).symm k) i

noncomputable def mixPrice (p : ℕ) : ℝ := 144 * ((Nat.clog 2 p:ℝ)+1)^5

theorem block_moment (σ : Global.Reader.Graph r) (hr : 0 < r) (hs : Spectral σ)
    (x : Fin r → Fin (q^s) → Bool) (a : Fin r → ℕ) (ha : ∀ j, a j ≤ q^s)
    (hx : ∀ j i, x j i = decide (i.val < a j))
    {μ : ℝ} (hm : ((∑ j, a j:ℕ):ℝ)/r ≤ μ) :
    (∑ k, (wt (mixedBlock (q := q) (s := s) σ x k):ℝ)^2) ≤
      (mixPrice (q^s)+μ) * (∑ j, a j:ℕ) := by
  let π := rowPerm σ (Nat.clog 2 (q^s))
  have he (k : Fin r) :
      wt (mixedBlock (q := q) (s := s) σ x k) = mixCount π (fun _ => 0) a k := by
    let f := fun i : Fin (q^s) => x ((π i.val).symm k) i
    refine (wt_comp_equiv finFunctionFinEquiv f).trans ?_
    simp only [f, hx, wt_eq_weight]
    exact Init.mixed_weight π _ ha k
  simp only [he]
  rw [uncenter hr (sum_mixCount π _ a), add_mul]
  exact add_le_add (mixer_band σ hs (p := q^s) (b := 0) (fun _ => 0) a
    (.inl fun _ _ => rfl) (fun j => by rw [zero_add]; exact ha j))
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

def blocks (σ : Global.Reader.Graph r) (x : ι → Fin r → Fin (q^s) → Bool)
    (k : ι × Fin r) : Pos q s → Bool :=
  mixedBlock σ (x k.1) k.2

theorem blocks_moment (σ : Global.Reader.Graph r) (hr : 0 < r) (hs : Spectral σ)
    (x : ι → Fin r → Fin (q^s) → Bool) (a : ι → Fin r → ℕ) (ha : ∀ b j, a b j ≤ q^s)
    (hx : ∀ b j i, x b j i = decide (i.val < a b j))
    {μ : ℝ} (hm : ∀ b, ((∑ j, a b j:ℕ):ℝ)/r ≤ μ) :
    (∑ k, (wt (blocks (q := q) (s := s) σ x k):ℝ)^2) ≤
      (mixPrice (q^s)+μ) * (∑ b, ∑ j, a b j:ℕ) := by
  rw [Fintype.sum_prod_type, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun b _ =>
    block_moment (q := q) (s := s) σ hr hs (x b) (a b) (ha b) (hx b) (hm b)

end ExplicitMajority.Pool
