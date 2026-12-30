import ExplicitMajority.Mixer.Walk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Prod

/-!
# The nonbacktracking walk estimate and aligned blocks of rows

Manuscript, §3.3, proof of Lemma 6, equation (walk-block). The graph is given by three
permutations `σ : Fin 3 → Equiv.Perm (Fin w)` (three perfect matchings: color `c` joins left `j`
to right `σ c j`). The **graph provider's guarantee** is `Spectral σ`: the bipartite adjacency map
`x ↦ (k ↦ Σ_c x((σ c)⁻¹ k))` has norm at most `2√2` on vectors of sum zero, stated in squared
form. A cubic bipartite Ramanujan multigraph satisfies it (Marcus–Spielman–Srivastava; Cohen
constructs one in polynomial time); constructing it is a separate work package, so it is a
hypothesis here. For `w ≤ 1` every `σ` satisfies it (`spectral_of_le_one`).

On the vertices `Bool × Fin w` (side, label) the matching of color `c` is an involution `matchV σ c`
and `mAct σ c` is its permutation matrix `M_c`. `adj σ = Σ_c M_c` is the adjacency matrix `M`;
on vectors of sum zero on each side (`Centered`) it is symmetric with `‖M‖ ≤ 2√2` (`adj_norm`).

* `suffixOp σ c h` (`E_h^c`) sums the permutation matrices of the `2^h` walks of length `h` whose
  first color differs from `c`, and `nbOp σ h` (`S_h`) those of all walks of length `h` without
  immediate reversals. Counting the forbidden last edge gives the recurrence
  `S_0 = I`, `S_1 = M`, `S_2 = M² − 3I`, `S_{h+3} = M S_{h+2} − 2 S_{h+1}` (`nbOp_one`, `nbOp_two`,
  `nbOp_rec`), and `E_{h+1}^c = S_{h+1} − E_h^c M_c` (`suffixOp_succ_eq`).
* **The nonbacktracking estimate** (Alon–Benjamini–Lubetzky–Sodin): on centered vectors
  `‖S_h‖ ≤ (3/2)(h+1)2^{h/2}` (`nbOp_norm_le`). The manuscript reads it off Chebyshev polynomials;
  here it follows from a conserved energy of the recurrence (`energy_bound`):
  `R_h = ‖x_h‖² − ⟨M x_h, x_{h−1}⟩ + 2‖x_{h−1}‖²` satisfies `R_{h+1} = 2 R_h` for `h ≥ 2`, starts
  at `R_2 = 9‖x_0‖² − ‖x_1‖²`, and bounds `‖x_h − M x_{h−1}/2‖²` for `h ≥ 2`. Summing the recurrence for `E` gives
  `‖E_h^c‖ ≤ 6(h+1)2^{h/2}` (`suffixOp_norm_le`).
* **Aligned blocks** (`walk_block`): for every aligned block of `2^h` rows (`h ≤ s`) and every
  vector `f` of sum zero on the columns, the pushforward of `f` by the sum of the block's row
  permutations has squared norm at most `36(h+1)² 2^h ‖f‖²`: the block's rows share their prefix
  walk (`rowPerm_factor`), which only relabels the columns, and the suffixes form `E_h^c`
  (`suffixOp_emb`). The inverse row permutations satisfy the same bound (`walk_block_inv`),
  because their block sum is the transpose (`adjoint_bound`).
-/

namespace ExplicitMajority

namespace Mixer

open Finset

/-! ### Inequalities for finite sums -/

theorem sum_sq_nonneg {ι : Type*} [Fintype ι] (A : ι → ℝ) : 0 ≤ ∑ v, A v ^ 2 :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sum_mul_le_sqrt {ι : Type*} [Fintype ι] (A B : ι → ℝ) :
    ∑ v, A v * B v ≤ √(∑ v, A v ^ 2) * √(∑ v, B v ^ 2) := by
  rw [← Real.sqrt_mul (sum_sq_nonneg A)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _))

/-- Minkowski's inequality for the Euclidean norm `√(Σ v, A v ^ 2)`. -/
theorem sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (A B : ι → ℝ) :
    √(∑ v, (A v + B v) ^ 2) ≤ √(∑ v, A v ^ 2) + √(∑ v, B v ^ 2) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hexp : ∑ v, (A v + B v) ^ 2 = ∑ v, A v ^ 2 + 2 * ∑ v, A v * B v + ∑ v, B v ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [hexp]
  nlinarith [Real.sq_sqrt (sum_sq_nonneg A), Real.sq_sqrt (sum_sq_nonneg B),
    sum_mul_le_sqrt A B]

theorem sqrt_sum_sq_sub_le {ι : Type*} [Fintype ι] (A B : ι → ℝ) :
    √(∑ v, (A v - B v) ^ 2) ≤ √(∑ v, A v ^ 2) + √(∑ v, B v ^ 2) := by
  have h := sqrt_sum_sq_add_le A (fun v => -B v)
  simp only [neg_sq, ← sub_eq_add_neg] at h
  exact h

theorem sqrt_sum_sq_smul {ι : Type*} [Fintype ι] (a : ℝ) (A : ι → ℝ) :
    √(∑ v, (a * A v) ^ 2) = |a| * √(∑ v, A v ^ 2) := by
  simp only [mul_pow]
  rw [← mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- **The transpose has the same norm on vectors of sum zero.** If `⟨P f, g⟩ = ⟨f, Q g⟩`, `Q`
keeps sums zero and `‖P f‖² ≤ K‖f‖²` for `f` of sum zero, then `‖Q g‖² ≤ K‖g‖²` for `g` of sum
zero. -/
theorem adjoint_bound {ι : Type*} [Fintype ι] (P Q : (ι → ℝ) → (ι → ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (hadj : ∀ f g, ∑ i, P f i * g i = ∑ i, f i * Q g i)
    (hQ : ∀ g, ∑ i, g i = 0 → ∑ i, Q g i = 0)
    (hP : ∀ f, ∑ i, f i = 0 → ∑ i, P f i ^ 2 ≤ K * ∑ i, f i ^ 2) (g : ι → ℝ)
    (hg : ∑ i, g i = 0) : ∑ i, Q g i ^ 2 ≤ K * ∑ i, g i ^ 2 := by
  set a := ∑ i, Q g i ^ 2 with ha
  have h1 : a = ∑ i, P (Q g) i * g i := by
    rw [hadj, ha]; exact sum_congr rfl fun i _ => by ring
  have h2 : a ^ 2 ≤ K * a * ∑ i, g i ^ 2 := by
    rw [h1]
    calc (∑ i, P (Q g) i * g i) ^ 2 ≤ (∑ i, P (Q g) i ^ 2) * ∑ i, g i ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (K * a) * ∑ i, g i ^ 2 :=
          mul_le_mul_of_nonneg_right (hP _ (hQ g hg)) (sum_sq_nonneg g)
      _ = K * (∑ i, P (Q g) i * g i) * ∑ i, g i ^ 2 := by rw [← h1]
  have ha0 : 0 ≤ a := sum_sq_nonneg _
  rcases ha0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg hK (sum_sq_nonneg g)
  · nlinarith [sum_sq_nonneg g]

/-! ### The graph provider's guarantee -/

variable {w : ℕ} (σ : Fin 3 → Equiv.Perm (Fin w))

/-- **The graph provider's guarantee**: the bipartite adjacency map of the three matchings,
`x ↦ (k ↦ Σ_c x((σ c)⁻¹ k))`, has norm at most `2√2` on vectors of sum zero (squared form). -/
def Spectral : Prop :=
  ∀ x : Fin w → ℝ, ∑ i, x i = 0 → ∑ k, (∑ c, x ((σ c).symm k)) ^ 2 ≤ 8 * ∑ i, x i ^ 2

/-- On at most one column every choice works: vectors of sum zero vanish. -/
theorem spectral_of_le_one (hw : w ≤ 1) : Spectral σ := by
  intro x hx
  have hx0 : ∀ i, x i = 0 := by
    intro i
    have : (Finset.univ : Finset (Fin w)) = {i} := by
      ext j; simp only [mem_univ, mem_singleton, true_iff]; omega
    rw [this, sum_singleton] at hx; exact hx
  simp [hx0]

/-- The transposed adjacency map `y ↦ (i ↦ Σ_c y(σ c i))` satisfies the same bound. -/
theorem spectral_transpose (hσ : Spectral σ) (y : Fin w → ℝ) (hy : ∑ k, y k = 0) :
    ∑ i, (∑ c, y (σ c i)) ^ 2 ≤ 8 * ∑ k, y k ^ 2 := by
  refine adjoint_bound (fun x k => ∑ c, x ((σ c).symm k)) (fun y i => ∑ c, y (σ c i))
    (by norm_num) ?_ ?_ hσ y hy
  · intro x y
    simp only [sum_mul, mul_sum]
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i c => x i * y (σ c i))]
    refine sum_congr rfl fun c _ => ?_
    exact (Equiv.sum_comp (σ c) fun k => x ((σ c).symm k) * y k).symm.trans
      (by simp only [Equiv.symm_apply_apply])
  · intro y hy
    rw [sum_comm]
    simp only [Equiv.sum_comp (σ _) y, hy, sum_const_zero]

/-! ### Vertices, matchings and the walk sums -/

/-- The matching of color `c` as an involution of the vertices `(side, label)`. -/
def matchV (c : Fin 3) : Equiv.Perm (Bool × Fin w) where
  toFun v := (!v.1, stepL σ v.1 c v.2)
  invFun v := (!v.1, stepL σ v.1 c v.2)
  left_inv v := by rcases v with ⟨_ | _, j⟩ <;> simp [stepL]
  right_inv v := by rcases v with ⟨_ | _, j⟩ <;> simp [stepL]

@[simp] theorem matchV_apply (c : Fin 3) (v : Bool × Fin w) :
    matchV σ c v = (!v.1, stepL σ v.1 c v.2) := rfl

@[simp] theorem matchV_matchV (c : Fin 3) (v : Bool × Fin w) : matchV σ c (matchV σ c v) = v :=
  (matchV σ c).left_inv v

/-- `M_c`: the permutation matrix of the matching of color `c`, acting on vectors on the vertices
by pullback (which is also the pushforward, since the matching is an involution). -/
def mAct (c : Fin 3) : (Bool × Fin w → ℝ) →+ (Bool × Fin w → ℝ) where
  toFun G v := G (matchV σ c v)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem mAct_apply (c : Fin 3) (G : Bool × Fin w → ℝ) (v : Bool × Fin w) :
    mAct σ c G v = G (matchV σ c v) := rfl

@[simp] theorem mAct_mAct (c : Fin 3) (G : Bool × Fin w → ℝ) : mAct σ c (mAct σ c G) = G := by
  funext v; simp only [mAct_apply, matchV_matchV]

/-- The adjacency matrix `M = M_0 + M_1 + M_2`. -/
def adj : (Bool × Fin w → ℝ) →+ (Bool × Fin w → ℝ) := ∑ c, mAct σ c

theorem adj_apply (G : Bool × Fin w → ℝ) : adj σ G = ∑ c, mAct σ c G := by
  simp only [adj, AddMonoidHom.finsetSum_apply]

/-- `E_h^c`: the sum of the permutation matrices (pushforwards) of the `2^h` walks of length `h`
whose colors avoid immediate repetition and whose first color differs from `c`. The first step
acts first. -/
def suffixOp : Fin 3 → ℕ → (Bool × Fin w → ℝ) →+ (Bool × Fin w → ℝ)
  | _, 0 => AddMonoidHom.id _
  | c, h + 1 => ∑ e : Bool, (suffixOp (nextColor c e) h).comp (mAct σ (nextColor c e))

/-- `S_h`: the sum of the permutation matrices of all walks of length `h` without immediate
reversals: a first color `c`, then a suffix after `c`. -/
def nbOp : ℕ → (Bool × Fin w → ℝ) →+ (Bool × Fin w → ℝ)
  | 0 => AddMonoidHom.id _
  | h + 1 => ∑ c, (suffixOp σ c h).comp (mAct σ c)

@[simp] theorem suffixOp_zero (c : Fin 3) (G : Bool × Fin w → ℝ) : suffixOp σ c 0 G = G := rfl

theorem suffixOp_succ (c : Fin 3) (h : ℕ) (G : Bool × Fin w → ℝ) :
    suffixOp σ c (h + 1) G =
      ∑ e : Bool, suffixOp σ (nextColor c e) h (mAct σ (nextColor c e) G) := by
  simp only [suffixOp, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]

@[simp] theorem nbOp_zero (G : Bool × Fin w → ℝ) : nbOp σ 0 G = G := rfl

theorem nbOp_succ (h : ℕ) (G : Bool × Fin w → ℝ) :
    nbOp σ (h + 1) G = ∑ c, suffixOp σ c h (mAct σ c G) := by
  simp only [nbOp, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]

theorem sum_fin3_split {M : Type*} [AddCommMonoid M] (F : Fin 3 → M) (c : Fin 3) :
    ∑ c', F c' = F c + ∑ e : Bool, F (nextColor c e) := by
  rw [Fintype.sum_bool, Fin.sum_univ_three]
  fin_cases c <;> simp [nextColor] <;> abel

theorem sum_sum_nextColor {M : Type*} [AddCommMonoid M] (F : Fin 3 → M) :
    ∑ c, ∑ e : Bool, F (nextColor c e) = 2 • ∑ c, F c := by
  simp only [Fintype.sum_bool, Fin.sum_univ_three, nextColor]
  simp only [Fin.isValue, ↓reduceIte, Bool.false_eq_true]
  rw [two_nsmul]
  simp only [show (0 : Fin 3) + 1 + 1 = 2 from rfl, show (0 : Fin 3) + 1 + 0 = 1 from rfl,
    show (1 : Fin 3) + 1 + 1 = 0 from rfl, show (1 : Fin 3) + 1 + 0 = 2 from rfl,
    show (2 : Fin 3) + 1 + 1 = 1 from rfl, show (2 : Fin 3) + 1 + 0 = 0 from rfl]
  abel

/-- **The suffix recurrence** `E_{h+1}^c = S_{h+1} − E_h^c M_c`: the walks of length `h+1` whose
first color is `c` are `M_c` followed by a suffix after `c`. -/
theorem suffixOp_succ_eq (c : Fin 3) (h : ℕ) (G : Bool × Fin w → ℝ) :
    suffixOp σ c (h + 1) G = nbOp σ (h + 1) G - suffixOp σ c h (mAct σ c G) := by
  rw [nbOp_succ, sum_fin3_split (fun c' => suffixOp σ c' h (mAct σ c' G)) c, suffixOp_succ]
  abel

theorem sum_suffixOp_zero (G : Bool × Fin w → ℝ) : ∑ c, suffixOp σ c 0 G = 3 • G := by
  simp

theorem sum_suffixOp_succ (k : ℕ) (G : Bool × Fin w → ℝ) :
    ∑ c, suffixOp σ c (k + 1) G = 2 • nbOp σ (k + 1) G := by
  simp only [suffixOp_succ]
  rw [sum_sum_nextColor (fun c' => suffixOp σ c' k (mAct σ c' G)), nbOp_succ]

theorem nbOp_succ_succ (h : ℕ) (G : Bool × Fin w → ℝ) :
    nbOp σ (h + 2) G = nbOp σ (h + 1) (adj σ G) - ∑ c, suffixOp σ c h G := by
  rw [nbOp_succ]
  simp only [suffixOp_succ_eq, mAct_mAct, sum_sub_distrib]
  rw [adj_apply, map_sum]

/-- `S_1 = M`. -/
theorem nbOp_one (G : Bool × Fin w → ℝ) : nbOp σ 1 G = adj σ G := by
  rw [nbOp_succ, adj_apply]; rfl

/-- `S_2 = M² − 3I`: of the `3 · 3` walks of length two, the three immediate reversals return. -/
theorem nbOp_two (G : Bool × Fin w → ℝ) : nbOp σ 2 G = adj σ (adj σ G) - 3 • G := by
  rw [nbOp_succ_succ, sum_suffixOp_zero, nbOp_one]

theorem nbOp_three (k : ℕ) (G : Bool × Fin w → ℝ) :
    nbOp σ (k + 3) G = nbOp σ (k + 2) (adj σ G) - 2 • nbOp σ (k + 1) G := by
  rw [nbOp_succ_succ, sum_suffixOp_succ]

/-- Every `S_h` commutes with `M`. -/
theorem nbOp_adj (h : ℕ) (G : Bool × Fin w → ℝ) : nbOp σ h (adj σ G) = adj σ (nbOp σ h G) := by
  induction h using Nat.strong_induction_on generalizing G with
  | _ h ih =>
    match h, ih with
    | 0, _ => rfl
    | 1, _ => simp only [nbOp_one]
    | 2, _ => rw [nbOp_two, nbOp_two, map_sub, map_nsmul]
    | k + 3, ih =>
      rw [nbOp_three, nbOp_three, ih (k + 2) (by omega), ih (k + 1) (by omega), map_sub,
        map_nsmul]

/-- **The nonbacktracking recurrence** `S_{h+3} = M S_{h+2} − 2 S_{h+1}`: of the walks
`M S_{h+2}`, those that reverse their last edge are counted by `2 S_{h+1}`. -/
theorem nbOp_rec (k : ℕ) (G : Bool × Fin w → ℝ) :
    nbOp σ (k + 3) G = adj σ (nbOp σ (k + 2) G) - 2 • nbOp σ (k + 1) G := by
  rw [nbOp_three, nbOp_adj]

/-! ### Centered vectors, symmetry and norms -/

/-- Vectors on the vertices whose sum is zero on each side separately. -/
def Centered (G : Bool × Fin w → ℝ) : Prop :=
  (∑ k, G (false, k) = 0) ∧ ∑ k, G (true, k) = 0

theorem centered_zero : Centered (w := w) 0 := by simp [Centered]

theorem Centered.add {G H : Bool × Fin w → ℝ} (hG : Centered G) (hH : Centered H) :
    Centered (G + H) := by
  simp only [Centered, Pi.add_apply, sum_add_distrib, hG.1, hG.2, hH.1, hH.2, add_zero,
    and_self]

theorem Centered.sub {G H : Bool × Fin w → ℝ} (hG : Centered G) (hH : Centered H) :
    Centered (G - H) := by
  simp only [Centered, Pi.sub_apply, sum_sub_distrib, hG.1, hG.2, hH.1, hH.2, sub_zero,
    and_self]

theorem Centered.nsmul {G : Bool × Fin w → ℝ} (hG : Centered G) (n : ℕ) : Centered (n • G) := by
  simp only [Centered, Pi.smul_apply, ← smul_sum, hG.1, hG.2, smul_zero, and_self]

theorem centered_sum {ι : Type*} (s : Finset ι) (G : ι → Bool × Fin w → ℝ)
    (h : ∀ i ∈ s, Centered (G i)) : Centered (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using centered_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Centered.mAct {G : Bool × Fin w → ℝ} (hG : Centered G) (c : Fin 3) :
    Centered (mAct σ c G) := by
  constructor
  · simp only [mAct_apply, matchV_apply, Bool.not_false, stepL, Bool.false_eq_true, ↓reduceIte]
    rw [Equiv.sum_comp (σ c) fun k => G (true, k)]; exact hG.2
  · simp only [mAct_apply, matchV_apply, Bool.not_true, stepL, ↓reduceIte]
    rw [Equiv.sum_comp (σ c).symm fun k => G (false, k)]; exact hG.1

theorem Centered.adj {G : Bool × Fin w → ℝ} (hG : Centered G) : Centered (adj σ G) := by
  rw [adj_apply]; exact centered_sum _ _ fun c _ => hG.mAct σ c

theorem Centered.suffixOp {G : Bool × Fin w → ℝ} (hG : Centered G) (c : Fin 3) (h : ℕ) :
    Centered (suffixOp σ c h G) := by
  induction h generalizing c G with
  | zero => exact hG
  | succ h ih =>
    rw [suffixOp_succ]; exact centered_sum _ _ fun e _ => ih (hG.mAct σ _) _

theorem Centered.nbOp {G : Bool × Fin w → ℝ} (hG : Centered G) (h : ℕ) :
    Centered (nbOp σ h G) := by
  cases h with
  | zero => exact hG
  | succ h => rw [nbOp_succ]; exact centered_sum _ _ fun c _ => (hG.mAct σ c).suffixOp σ c h

theorem sum_sq_mAct (c : Fin 3) (G : Bool × Fin w → ℝ) :
    ∑ v, mAct σ c G v ^ 2 = ∑ v, G v ^ 2 :=
  Equiv.sum_comp (matchV σ c) fun v => G v ^ 2

theorem inner_mAct (c : Fin 3) (G H : Bool × Fin w → ℝ) :
    ∑ v, mAct σ c G v * H v = ∑ v, G v * mAct σ c H v := by
  rw [← Equiv.sum_comp (matchV σ c) fun v => mAct σ c G v * H v]
  simp only [mAct_apply, matchV_matchV]

/-- `M` is symmetric. -/
theorem inner_adj (G H : Bool × Fin w → ℝ) :
    ∑ v, adj σ G v * H v = ∑ v, G v * adj σ H v := by
  simp only [adj_apply, Finset.sum_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun v c => G v * mAct σ c H v)]
  exact sum_congr rfl fun c _ => inner_mAct σ c G H

/-- `‖M G‖² ≤ 8‖G‖²` on centered vectors: `M` maps the left half by the adjacency map and the
right half by its transpose. -/
theorem adj_norm (hσ : Spectral σ) {G : Bool × Fin w → ℝ} (hG : Centered G) :
    ∑ v, adj σ G v ^ 2 ≤ 8 * ∑ v, G v ^ 2 := by
  have hl : ∀ i, adj σ G (false, i) = ∑ c, G (true, σ c i) := by
    intro i; simp [adj_apply, Finset.sum_apply, stepL]
  have hr : ∀ k, adj σ G (true, k) = ∑ c, G (false, (σ c).symm k) := by
    intro k; simp [adj_apply, Finset.sum_apply, stepL]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hl, hr]
  have h1 := hσ (fun j => G (false, j)) hG.1
  have h2 := spectral_transpose σ hσ (fun j => G (true, j)) hG.2
  linarith

/-! ### The energy argument -/

/-- **The nonbacktracking estimate from a conserved energy.** Let `M` be symmetric with
`‖M x‖² ≤ 8‖x‖²` on a set `W` containing the sequence `x`, and let `x` follow the recurrence
of `S_h x_0`: `x_1 = M x_0`, `x_2 = M x_1 − 3 x_0`, `x_{k+3} = M x_{k+2} − 2 x_{k+1}`. Then
`‖x_h‖ ≤ (3/2)(h+1) 2^{h/2} ‖x_0‖`. -/
theorem energy_bound {ι : Type*} [Fintype ι] (M : (ι → ℝ) → (ι → ℝ)) (W : (ι → ℝ) → Prop)
    (hsym : ∀ G H, ∑ v, M G v * H v = ∑ v, G v * M H v)
    (hnorm : ∀ G, W G → ∑ v, M G v ^ 2 ≤ 8 * ∑ v, G v ^ 2)
    (x : ℕ → ι → ℝ) (hxW : ∀ h, W (x h)) (h1 : x 1 = M (x 0)) (h2 : x 2 = M (x 1) - 3 • x 0)
    (hrec : ∀ k, x (k + 3) = M (x (k + 2)) - 2 • x (k + 1)) (h : ℕ) :
    √(∑ v, x h v ^ 2) ≤ 3 / 2 * (h + 1) * √2 ^ h * √(∑ v, x 0 v ^ 2) := by
  -- the energy `R k = R_{k+2}`
  set R : ℕ → ℝ := fun k => ∑ v, x (k + 2) v ^ 2 - ∑ v, M (x (k + 2)) v * x (k + 1) v +
    2 * ∑ v, x (k + 1) v ^ 2 with hR
  have hRstep : ∀ k, R (k + 1) = 2 * R k := by
    intro k
    have hx := hrec k
    have e1 : ∀ v, x (k + 3) v = M (x (k + 2)) v - 2 * x (k + 1) v := fun v => by
      rw [hx]; simp [nsmul_eq_mul]
    have hs := hsym (x (k + 3)) (x (k + 2))
    simp only [hR]
    -- R(k+1) = ‖x_{k+3}‖² − ⟨x_{k+3}, M x_{k+2}⟩ + 2‖x_{k+2}‖²
    have hA : ∑ v, x (k + 3) v ^ 2 - ∑ v, x (k + 3) v * M (x (k + 2)) v =
        -2 * ∑ v, x (k + 3) v * x (k + 1) v := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by rw [e1 v]; ring
    have hB : ∑ v, M (x (k + 2)) v * x (k + 1) v =
        ∑ v, x (k + 3) v * x (k + 1) v + 2 * ∑ v, x (k + 1) v ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by rw [e1 v]; ring
    rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl, hs]
    linarith
  have hR0 : R 0 ≤ 9 * ∑ v, x 0 v ^ 2 := by
    have e1 : ∀ v, x 1 v = M (x 0) v := fun v => by rw [h1]
    have e2 : ∀ v, x 2 v = M (x 1) v - 3 * x 0 v := fun v => by rw [h2]; simp [nsmul_eq_mul]
    have hs1 := hsym (x 2) (x 1)
    have hs0 := hsym (x 1) (x 0)
    have hA : ∑ v, x 2 v * M (x 1) v = ∑ v, x 2 v ^ 2 + 3 * ∑ v, x 2 v * x 0 v := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by rw [e2 v]; ring
    have hB : ∑ v, x 2 v * x 0 v = ∑ v, M (x 1) v * x 0 v - 3 * ∑ v, x 0 v ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by rw [e2 v]; ring
    have hC : ∑ v, x 1 v * M (x 0) v = ∑ v, x 1 v ^ 2 :=
      sum_congr rfl fun v _ => by rw [e1 v]; ring
    simp only [hR]
    rw [show (0 : ℕ) + 2 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl, hs1, hA, hB, hs0, hC]
    nlinarith [sum_sq_nonneg (x 1)]
  have hRk : ∀ k, R k ≤ 2 ^ k * (9 * ∑ v, x 0 v ^ 2) := by
    intro k
    induction k with
    | zero => simpa using hR0
    | succ k ih => rw [hRstep, pow_succ]; nlinarith
  -- `‖x_{k+2} − M x_{k+1}/2‖² ≤ R k`
  have hdev : ∀ k, ∑ v, (x (k + 2) v - (1 / 2) * M (x (k + 1)) v) ^ 2 ≤ R k := by
    intro k
    have hn := hnorm _ (hxW (k + 1))
    have hs := hsym (x (k + 2)) (x (k + 1))
    have hexp : ∑ v, (x (k + 2) v - (1 / 2) * M (x (k + 1)) v) ^ 2 =
        ∑ v, x (k + 2) v ^ 2 - ∑ v, x (k + 2) v * M (x (k + 1)) v +
          (1 / 4) * ∑ v, M (x (k + 1)) v ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    simp only [hR]
    rw [hexp, hs]
    linarith
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hpow : ∀ k : ℕ, √((2 : ℝ) ^ k) = √2 ^ k := fun k => by
    rw [show (2 : ℝ) ^ k = (√2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, hsq2]]
    exact Real.sqrt_sq (pow_nonneg hs2 k)
  set n0 := √(∑ v, x 0 v ^ 2) with hn0
  have hn0nn : 0 ≤ n0 := Real.sqrt_nonneg _
  -- one step: `‖x_{k+2}‖ ≤ √2 ‖x_{k+1}‖ + 3 · 2^{k/2} ‖x_0‖`
  have hstep : ∀ k, √(∑ v, x (k + 2) v ^ 2) ≤
      √2 * √(∑ v, x (k + 1) v ^ 2) + 3 * √2 ^ k * n0 := by
    intro k
    have htri := sqrt_sum_sq_add_le (fun v => (1 / 2) * M (x (k + 1)) v)
      (fun v => x (k + 2) v - (1 / 2) * M (x (k + 1)) v)
    simp only [add_sub_cancel] at htri
    have hM : √(∑ v, ((1 / 2) * M (x (k + 1)) v) ^ 2) ≤ √2 * √(∑ v, x (k + 1) v ^ 2) := by
      rw [sqrt_sum_sq_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.sqrt_mul' _
        (sum_sq_nonneg _)]
      have := Real.sqrt_le_sqrt (hnorm _ (hxW (k + 1)))
      rw [Real.sqrt_mul' _ (sum_sq_nonneg _),
        show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
      rw [Real.sqrt_mul' _ (sum_sq_nonneg _)]
      nlinarith [Real.sqrt_nonneg (∑ v, M (x (k + 1)) v ^ 2),
        Real.sqrt_nonneg (∑ v, x (k + 1) v ^ 2)]
    have hD : √(∑ v, (x (k + 2) v - (1 / 2) * M (x (k + 1)) v) ^ 2) ≤ 3 * √2 ^ k * n0 := by
      have h9 := (hdev k).trans (hRk k)
      calc √(∑ v, (x (k + 2) v - (1 / 2) * M (x (k + 1)) v) ^ 2)
          ≤ √(2 ^ k * (9 * ∑ v, x 0 v ^ 2)) := Real.sqrt_le_sqrt h9
        _ = 3 * √2 ^ k * n0 := by
          rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul' _ (sum_sq_nonneg _),
            show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), hpow k]
          ring
    linarith
  -- for `h ≥ 1`: `‖x_h‖ ≤ (3h+1)/2 · 2^{h/2} ‖x_0‖`
  have hmain : ∀ k : ℕ, √(∑ v, x (k + 1) v ^ 2) ≤ (3 * ((k : ℝ) + 1) + 1) / 2 * √2 ^ (k + 1) * n0 := by
    intro k
    induction k with
    | zero =>
      have h8 := Real.sqrt_le_sqrt (hnorm _ (hxW 0))
      rw [Real.sqrt_mul' _ (sum_sq_nonneg _), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h8
      rw [h1]
      norm_num
      linarith
    | succ k ih =>
      have hk : √(∑ v, x (k + 1 + 1) v ^ 2) ≤
          √2 * √(∑ v, x (k + 1) v ^ 2) + 3 * √2 ^ k * n0 := hstep k
      have e1 : √2 ^ (k + 1 + 1) = √2 ^ k * 2 := by
        rw [show k + 1 + 1 = k + 2 from rfl, pow_add, hsq2]
      have e2 : √2 ^ (k + 1) = √2 ^ k * √2 := pow_succ _ _
      rw [e1]
      rw [e2] at ih
      push_cast
      have h3 : √2 * √(∑ v, x (k + 1) v ^ 2) ≤
          √2 * ((3 * ((k : ℝ) + 1) + 1) / 2 * (√2 ^ k * √2) * n0) :=
        mul_le_mul_of_nonneg_left ih hs2
      have e3 : √2 * ((3 * ((k : ℝ) + 1) + 1) / 2 * (√2 ^ k * √2) * n0) =
          (3 * ((k : ℝ) + 1) + 1) / 2 * (√2 ^ k * 2) * n0 := by
        rw [show √2 * ((3 * ((k : ℝ) + 1) + 1) / 2 * (√2 ^ k * √2) * n0) =
          (3 * ((k : ℝ) + 1) + 1) / 2 * (√2 ^ k * √2 ^ 2) * n0 by ring, hsq2]
      have hpk : 0 ≤ √2 ^ k * n0 := mul_nonneg (pow_nonneg hs2 k) hn0nn
      nlinarith
  cases h with
  | zero => simp only [pow_zero, CharP.cast_eq_zero, zero_add, mul_one]; linarith
  | succ k =>
    refine (hmain k).trans ?_
    push_cast
    have : 0 ≤ √2 ^ (k + 1) * n0 := mul_nonneg (pow_nonneg hs2 _) hn0nn
    nlinarith

/-! ### The norms of `S_h` and `E_h^c` -/

/-- **The nonbacktracking estimate** (Alon–Benjamini–Lubetzky–Sodin):
`‖S_h G‖ ≤ (3/2)(h+1) 2^{h/2} ‖G‖` for centered `G`. -/
theorem nbOp_norm_le (hσ : Spectral σ) (h : ℕ) {G : Bool × Fin w → ℝ} (hG : Centered G) :
    √(∑ v, nbOp σ h G v ^ 2) ≤ 3 / 2 * (h + 1) * √2 ^ h * √(∑ v, G v ^ 2) :=
  energy_bound (adj σ) Centered (inner_adj σ) (fun _ hH => adj_norm σ hσ hH)
    (fun h => nbOp σ h G) (fun h => hG.nbOp σ h) (nbOp_one σ G)
    (by rw [nbOp_two, nbOp_one, nbOp_zero]) (fun k => nbOp_rec σ k G) h

/-- `‖E_h^c G‖ ≤ 6(h+1) 2^{h/2} ‖G‖` for centered `G`, by summing the recurrence
`E_{h+1}^c = S_{h+1} − E_h^c M_c`. -/
theorem suffixOp_norm_le (hσ : Spectral σ) (c : Fin 3) (h : ℕ) {G : Bool × Fin w → ℝ}
    (hG : Centered G) :
    √(∑ v, suffixOp σ c h G v ^ 2) ≤ 6 * (h + 1) * √2 ^ h * √(∑ v, G v ^ 2) := by
  induction h generalizing c G with
  | zero =>
    simp only [suffixOp_zero, pow_zero, CharP.cast_eq_zero, zero_add, mul_one]
    nlinarith [Real.sqrt_nonneg (∑ v, G v ^ 2)]
  | succ h ih =>
    rw [suffixOp_succ_eq]
    have h1 := nbOp_norm_le σ hσ (h + 1) hG
    have h2 := ih c (hG.mAct σ c)
    rw [sum_sq_mAct] at h2
    have htri := sqrt_sum_sq_sub_le (nbOp σ (h + 1) G) (suffixOp σ c h (mAct σ c G))
    simp only [Pi.sub_apply]
    have hs : (4 : ℝ) / 3 ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
    set a := √2 ^ h * √(∑ v, G v ^ 2) with ha
    have ha0 : 0 ≤ a := mul_nonneg (pow_nonneg hs2 h) (Real.sqrt_nonneg _)
    have e1 : 3 / 2 * ((↑(h + 1) : ℝ) + 1) * √2 ^ (h + 1) * √(∑ v, G v ^ 2) =
        3 / 2 * ((h : ℝ) + 2) * √2 * a := by rw [ha, pow_succ]; push_cast; ring
    have e2 : 6 * ((h : ℝ) + 1) * √2 ^ h * √(∑ v, G v ^ 2) = 6 * ((h : ℝ) + 1) * a := by
      rw [ha]; ring
    have e3 : 6 * ((↑(h + 1) : ℝ) + 1) * √2 ^ (h + 1) * √(∑ v, G v ^ 2) =
        6 * ((h : ℝ) + 2) * √2 * a := by rw [ha, pow_succ]; push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    have key : 6 * ((h : ℝ) + 1) ≤ 9 / 2 * ((h : ℝ) + 2) * √2 := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right key ha0]

end Mixer

end ExplicitMajority
