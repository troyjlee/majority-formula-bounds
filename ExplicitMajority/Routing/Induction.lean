import ExplicitMajority.Routing.Pass

/-!
# The signed induction with explicit losses (§7.3)

Manuscript §7.3, Lemma "Signed induction" (full lane width): with `Y_i` the marks arriving at pass
`i` (both comparisons at a paired pass), `Y_i ≲ 𝓔D^{u_i}`, the total permanent marks before copying
are `≲ 𝓔`, the arriving counts have centered squared deviations `≲ 𝓔D^{u_i}`, and at a paired pass
`Σ((A' − μ_A)² + (F' − μ_F)²) ≲ 𝓔D^{u_i}`, `Σ(|A' − μ_A| + |F' − μ_F|) + N_i|μ_A + μ_F| ≲ 𝓔D^{u_{i+1}}`.
"Each induction step adds at most a factor `T^{O(m)}`." Here every `≲` is an explicit factor.

**The model.** `Passes` holds, for each pass `i`, the columns `col i` and the raw marks arriving at
each column on the two signs, for the main comparison (`u`, `w`) and the companion (`uF`, `wF`, zero
at an unpaired pass), together with the common cap `L i`, the companion cap `K i`, the forward cut
`W i`, the main forward cut `Wm i` (`W_i^-` at a split pass, `= W i` otherwise) and the return cut
`V i`. Everything a pass does to these counts is part 1's exact operations (`Routing/Pass.lean`):
clipped signed counts `A`, `F`, the survivors of the pairings by rank (`survAbove`; an unpaired pass
is the case `F = 0`), the unsigned excess beyond the caps, and the routing by rank: survivors at
ranks `≤ Wm i` go to the next main comparison, `(Wm i, W i]` to the next companion, `(W i, V i]` wait
for pass `i + 2`, and the rest is permanent (`fwd`, `wait`, `perm`). The means are the raw means
(`meanQ`).

**The hypotheses**, each a statement of the manuscript:
* `Arrivals` — the arrivals of pass `i + 1` are the survivors forwarded by pass `i` and the strip
  waiting since pass `i − 1` (marks and signed marks; the row permutations only move marks), the
  companion gets exactly the ranks `(Wm i, W i]`, and the **mixer estimate**: the squared deviations
  of the arriving counts are at most `κ` times the arriving marks plus `dev` (the previous pass's
  first moment `Σ_c(|A − μ_A| + |F − μ_F| + 1)`), plus `β a_i` for the main comparison
  and `β E` for the companion when centering across lanes. Within a
  lane this is `arrivals_var_le` (Lemma 6 for the anchored ordinary bands, `interval_mixer` for the
  special bands), with the special bands' endpoint deviations converted into `dev` by
  `special_dev_le`: the four survivor families sliced to one band deviate by at most `6 · dev` in
  total (each family charges both endpoints, `bandDev_le`). With `n_o` ordinary and `n_s` special
  interval families per sign and `n_b` special bands this gives
  `κ = 2 (n_o + n_s) · 576 (t+1)^5 · max(1, 6 n_b)`. `lane_var_eq` and `lane_between_le` with the
  corner bound of Lemma "Lane order" give `β E` at full width. At a contraction the main
  comparison can use the larger `β a_i`, as in §7.4. The companion retains the smaller bound
  for its separate cap estimate. `Central` supplies the exact arrival identities.
* `FirstPass` — Corollary "Pooled counts" and the drift bound of §5.5: the first pass receives
  `≤ y₁ a₁` marks with squared deviations `≤ v₁ a₁`, signed total `≤ g₀ E`, and has no companion.
* `Relations` — the scales of §5.4 with rounding slack `ρ`: allowances `a i` (`𝓔D^{u_i}`, with
  `a (m+1) = E = 𝓔`) and companion allowances `aF i` (`𝓔D^{u_{i+2}+e_i}`); Cauchy–Schwarz scaling
  `N_i a_i ≤ ρ a_{i+1}²` ((eq:moment)), the tails at the cuts (`a_i ≤ ρ W_i a_{i+2}`,
  `a_i ≤ ρ V_i E`, `a_i ≤ ρ W⁻_i aF_i`), the excess at the caps (`a_i ≤ ρ L_i E`,
  `aF_{i−1} ≤ ρ K_i E`), and the routing at the ends: nothing waits from passes `0` and `m − 1`, and
  pass `m` returns everything (`V m = 0`). `Routing/Scales.lean` derives these from the exponents.
* `Dominated` — the **loss is dominated**: with the loss factor `Λ ≥ loss κ ρ β y₁ v₁ g₀`, every cap
  is at least twice `Λ^i` times the allowance per column, and every forward cut at least twice
  `Λ^i` times the signed-mean scale. In the manuscript this is "a cap that must dominate a mean gets
  an additional factor `T^{Cm²}`" and "the forward cut … exceeds this scale by a power `D^{Ω(c)}`".

**The conclusions** (`signed_induction`), for `1 ≤ i ≤ m`: arriving marks `≤ 2 Λ^i a_i`, squared
deviations `≤ K Λ^i a_i` (`K = lossK κ ρ β`), signed total `≤ Λ^i a_{i+1}`, the waiting strip leaving
pass `i < m` `≤ Λ^{i+1} a_{i+2}`, the permanent marks of passes `1, …, i` `≤ Λ^{i+1} E`, the paired
estimates (`Σ((A − μ_A)² + (F − μ_F)²) ≤ 2K Λ^i a_i` and `dev + |signed| ≤ 4ρK Λ^i a_{i+1}`); and
(`permanent_le`, the final pass where every strip has rejoined) the total permanent marks of all
`m` passes are `≤ Λ^{m+1} E`. (eq:band): at an unpaired pass every band (`band_le`), and at any pass
every band starting above the allowance threshold `2Λ^i (a_{i+1} + aF_{i−1}) / N_i`, which by the
invariant is at least twice both signed means (`band_le_above`; at a paired pass the ordinary bands
start above `Z_j`, which is above that threshold by `paired_band_scale`).

**The loss.** `Λ = loss κ ρ β y₁ v₁ g₀ = y₁ + v₁ + g₀ + 5ρK + 2`, `K = κ(ρ + 2) + 2β + 1`, and the
induction loses `Λ^{m+1}` in total. All inputs are `T^{O(1)}` in the manuscript's setting: `κ` from
the mixer constant `576 (t+1)^5` with `t = O(T)` and `T^{O(1)}` bands, `ρ = 4` (`Routing/Scales.lean`),
`β ≤ 1` once the corner bound `r X T^{O(m)} ≤ 𝓔` holds, and `y₁, v₁, g₀ = T^{O(1)}` from Corollary
"Pooled counts" and the drift bound. Then `Λ = T^{O(1)}` and the loss is `T^{O(m)}`, within the
manuscript's `T^{O(m²)}`.
-/

namespace ExplicitMajority

namespace Routing

open Finset

/-- The mean of column counts, as a rational number (so that it is computable). -/
def meanQ {ι : Type*} [Fintype ι] (y : ι → ℕ) : ℚ := (∑ c, (y c : ℚ)) / Fintype.card ι

theorem meanQ_cast {ι : Type*} [Fintype ι] (y : ι → ℕ) :
    (meanQ y : ℝ) = (∑ c, (y c : ℝ)) / Fintype.card ι := by
  unfold meanQ; push_cast; rfl

theorem meanQ_nonneg {ι : Type*} [Fintype ι] (y : ι → ℕ) : (0 : ℝ) ≤ meanQ y := by
  rw [meanQ_cast]; positivity

/-- **The passes of one round, at the column level.** -/
structure Passes where
  /-- The columns of pass `i` (baselines and lanes). -/
  col : ℕ → Type
  [fin : ∀ i, Fintype (col i)]
  /-- Raw low and high marks arriving at the main comparison of each column. -/
  u : ∀ i, col i → ℕ
  w : ∀ i, col i → ℕ
  /-- Raw low and high marks arriving at the companion comparison (zero at an unpaired pass). -/
  uF : ∀ i, col i → ℕ
  wF : ∀ i, col i → ℕ
  /-- The common cap, the companion cap, the forward cut, the main forward cut and the return
  cut. -/
  L : ℕ → ℕ
  K : ℕ → ℕ
  W : ℕ → ℕ
  Wm : ℕ → ℕ
  V : ℕ → ℕ

namespace Passes

attribute [instance] fin

variable (d : Passes)

/-- The number of columns of pass `i`. -/
def N (i : ℕ) : ℝ := Fintype.card (d.col i)

/-- The clipped signed counts of the main and of the companion column. -/
def A (i : ℕ) (c : d.col i) : ℤ := clipSigned (d.u i c) (d.w i c) (d.L i)
def F (i : ℕ) (c : d.col i) : ℤ := clipSigned (d.uF i c) (d.wF i c) (d.K i)

/-- The survivors of pass `i` at ranks above `z`, and their signed version. -/
def surv (i z : ℕ) : ℝ := ∑ c, (survAbove (d.A i c) (d.F i c) z : ℝ)
def ssurv (i z : ℕ) : ℝ := ∑ c, (sSurvAbove (d.A i c) (d.F i c) z : ℝ)

/-- Forwarded (ranks `≤ W i`, to the main comparison and the companion of pass `i + 1`), waiting
(ranks in `(W i, V i]`, for pass `i + 2`) and permanent (ranks `> V i`) survivors. -/
def fwd (i : ℕ) : ℝ := d.surv i 0 - d.surv i (d.W i)
def wait (i : ℕ) : ℝ := d.surv i (d.W i) - d.surv i (d.V i)
def perm (i : ℕ) : ℝ := d.surv i (d.V i)
def sfwd (i : ℕ) : ℝ := d.ssurv i 0 - d.ssurv i (d.W i)
def swait (i : ℕ) : ℝ := d.ssurv i (d.W i) - d.ssurv i (d.V i)
def sperm (i : ℕ) : ℝ := d.ssurv i (d.V i)

/-- The unsigned and signed excess beyond the caps (permanent). -/
def excess (i : ℕ) : ℝ :=
  ∑ c, ((capExcess (d.u i c) (d.w i c) (d.L i) : ℝ) + capExcess (d.uF i c) (d.wF i c) (d.K i))
def sexcess (i : ℕ) : ℝ :=
  ∑ c, ((sCapExcess (d.u i c) (d.w i c) (d.L i) : ℝ) + sCapExcess (d.uF i c) (d.wF i c) (d.K i))

/-- The marks arriving at the main and at the companion comparisons, and the signed total. -/
def mass (i : ℕ) : ℝ := ∑ c, ((d.u i c : ℝ) + d.w i c)
def cmass (i : ℕ) : ℝ := ∑ c, ((d.uF i c : ℝ) + d.wF i c)
def signed (i : ℕ) : ℝ := ∑ c, ((d.u i c : ℝ) - d.w i c + ((d.uF i c : ℝ) - d.wF i c))

/-- The centered squared deviations of the arriving counts, main and companion. -/
def var (i : ℕ) : ℝ := sqDev (d.u i) (meanQ (d.u i)) + sqDev (d.w i) (meanQ (d.w i))
def cvar (i : ℕ) : ℝ := sqDev (d.uF i) (meanQ (d.uF i)) + sqDev (d.wF i) (meanQ (d.wF i))

/-- The deviations of the clipped signed counts from their raw reference means, plus one per
column for rounding: the endpoint deviations of the special sources leaving pass `i`. -/
def dev (i : ℕ) : ℝ :=
  ∑ c, (|(d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))| +
    |(d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))| + 1)

/-- The permanent marks of passes `1, …, i`: permanent survivors and excess beyond the caps. -/
def permSum (i : ℕ) : ℝ := ∑ j ∈ Icc 1 i, (d.perm j + d.excess j)

/-! ### The hypotheses -/

/-- The arrivals of each pass: exact accounting of the mixing and the mixer estimate. -/
structure Arrivals (m : ℕ) (κ β E : ℝ) (a : ℕ → ℝ := fun _ => E) : Prop where
  /-- Pass `i + 1` receives the survivors forwarded by pass `i` and the strip waiting since pass
  `i − 1`. -/
  mass : ∀ i, 1 ≤ i → i < m → d.mass (i + 1) + d.cmass (i + 1) = d.fwd i + d.wait (i - 1)
  /-- The companion of pass `i + 1` receives the survivors of ranks `(Wm i, W i]`. -/
  comp : ∀ i, 1 ≤ i → i < m → d.cmass (i + 1) = d.surv i (d.Wm i) - d.surv i (d.W i)
  /-- The same for the signed marks. -/
  signed : ∀ i, 1 ≤ i → i < m → d.signed (i + 1) = d.sfwd i + d.swait (i - 1)
  /-- The mixer estimate for the main arrivals (ordinary bands and special sources). -/
  var : ∀ i, 2 ≤ i → i ≤ m → d.var i ≤ κ * (d.mass i + d.dev (i - 1)) + β * a i
  /-- The mixer estimate for the companion's arrivals. -/
  cvar : ∀ i, 2 ≤ i → i ≤ m → d.cvar i ≤ κ * d.cmass i + β * E

/-- The first pass (Corollary "Pooled counts" and the drift bound). -/
structure FirstPass (a : ℕ → ℝ) (E y₁ v₁ g₀ : ℝ) : Prop where
  mass : d.mass 1 ≤ y₁ * a 1
  comp : d.cmass 1 = 0
  var : d.var 1 ≤ v₁ * a 1
  drift : |d.signed 1| ≤ g₀ * E

/-- The relations between the scales of the passes (§5.4), with rounding slack `ρ`. -/
structure Relations (m : ℕ) (a aF : ℕ → ℝ) (E ρ : ℝ) : Prop where
  pos : 0 < E
  rho : 1 ≤ ρ
  floor : ∀ i, 1 ≤ i → i ≤ m + 1 → E ≤ a i
  last : a (m + 1) = E
  anti : ∀ i, 1 ≤ i → i ≤ m → a (i + 1) ≤ a i
  /-- Cauchy–Schwarz scaling, (eq:moment): `N_i a_i ≤ ρ a_{i+1}²`. -/
  cs : ∀ i, 1 ≤ i → i ≤ m → d.N i * a i ≤ ρ * a (i + 1) ^ 2
  /-- The waiting strip: `a_i ≤ ρ W_i a_{i+2}`. -/
  wait : ∀ i, 1 ≤ i → i + 2 ≤ m → a i ≤ ρ * d.W i * a (i + 2)
  /-- The signed permanent ranks: `a_i ≤ ρ V_i E`. -/
  ret : ∀ i, 1 ≤ i → i < m → a i ≤ ρ * d.V i * E
  /-- The excess at the common cap: `a_i ≤ ρ L_i E`. -/
  cap : ∀ i, 1 ≤ i → i ≤ m → a i ≤ ρ * d.L i * E
  /-- The companion's marks, from the tail at the main forward cut: `a_i ≤ ρ W⁻_i aF_i`. -/
  split : ∀ i, 1 ≤ i → i < m → a i ≤ ρ * d.Wm i * aF i
  /-- The excess at the companion cap: `aF_{i−1} ≤ ρ K_i E`. -/
  comp : ∀ i, 2 ≤ i → i ≤ m → aF (i - 1) ≤ ρ * d.K i * E
  compLe : ∀ i, 1 ≤ i → i < m → aF i ≤ a (i + 1)
  compNonneg : ∀ i, 0 ≤ aF i
  /-- The cuts are ordered: `W⁻_i ≤ W_i ≤ V_i`. -/
  cuts : ∀ i, d.Wm i ≤ d.W i ∧ d.W i ≤ d.V i
  /-- Nothing waits from pass `0` or from pass `m − 1`, and pass `m` returns everything. -/
  first : d.W 0 = d.V 0
  penult : d.W (m - 1) = d.V (m - 1)
  final : d.V m = 0
  capPos : ∀ i, 1 ≤ i → i ≤ m → 1 ≤ d.L i ∧ 1 ≤ d.K i
  cutPos : ∀ i, 1 ≤ i → i < m → 1 ≤ d.Wm i

/-- **The loss is dominated**: the caps exceed twice `Λ^i` times the allowance per column, and the
main forward cuts exceed twice `Λ^i` times the signed-mean scale. -/
structure Dominated (m : ℕ) (a aF : ℕ → ℝ) (Λ : ℝ) : Prop where
  cap : ∀ i, 1 ≤ i → i ≤ m → 2 * Λ ^ i * a i ≤ d.N i * d.L i
  ccap : ∀ i, 2 ≤ i → i ≤ m → 2 * Λ ^ i * aF (i - 1) ≤ d.N i * d.K i
  sep : ∀ i, 1 ≤ i → i < m → 2 * Λ ^ i * (a (i + 1) + aF (i - 1)) ≤ d.N i * d.Wm i

end Passes

/-- The variance factor of the induction. -/
def lossK (κ ρ β : ℝ) : ℝ := κ * (ρ + 2) + 2 * β + 1

/-- **The explicit loss factor** of one pass. -/
def loss (κ ρ β y₁ v₁ g₀ : ℝ) : ℝ := y₁ + v₁ + g₀ + 5 * ρ * lossK κ ρ β + 2

namespace Passes

variable {d : Passes}

/-! ### Facts about one pass -/

theorem N_nonneg (i : ℕ) : 0 ≤ d.N i := Nat.cast_nonneg _

theorem surv_nonneg (i z : ℕ) : 0 ≤ d.surv i z := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem surv_anti (i : ℕ) {z z' : ℕ} (h : z ≤ z') : d.surv i z' ≤ d.surv i z :=
  sum_le_sum fun c _ => by exact_mod_cast survAbove_anti _ _ h

theorem mass_nonneg (i : ℕ) : 0 ≤ d.mass i := sum_nonneg fun _ _ => by positivity
theorem cmass_nonneg (i : ℕ) : 0 ≤ d.cmass i := sum_nonneg fun _ _ => by positivity

theorem excess_nonneg (i : ℕ) : 0 ≤ d.excess i := sum_nonneg fun _ _ => by positivity

theorem var_nonneg (i : ℕ) : 0 ≤ d.var i := add_nonneg (sqDev_nonneg _ _) (sqDev_nonneg _ _)
theorem cvar_nonneg (i : ℕ) : 0 ≤ d.cvar i := add_nonneg (sqDev_nonneg _ _) (sqDev_nonneg _ _)

theorem abs_swait_le (i : ℕ) (h : d.W i ≤ d.V i) : |d.swait i| ≤ d.wait i := by
  unfold swait wait ssurv surv
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  have h1 := abs_sSurv_piece_le (d.A i c) (d.F i c) h
  have h2 := survAbove_anti (d.A i c) (d.F i c) h
  have : ((survAbove (d.A i c) (d.F i c) (d.W i) - survAbove (d.A i c) (d.F i c) (d.V i) : ℕ) : ℝ) =
      (survAbove (d.A i c) (d.F i c) (d.W i) : ℝ) - survAbove (d.A i c) (d.F i c) (d.V i) := by
    rw [Nat.cast_sub h2]
  rw [← this]
  have h1' : |((sSurvAbove (d.A i c) (d.F i c) (d.W i) - sSurvAbove (d.A i c) (d.F i c) (d.V i) : ℤ) : ℝ)| ≤
      ((survAbove (d.A i c) (d.F i c) (d.W i) - survAbove (d.A i c) (d.F i c) (d.V i) : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h1'
  exact h1'

theorem abs_sperm_le (i : ℕ) : |d.sperm i| ≤ d.perm i := by
  unfold sperm perm ssurv surv
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  exact_mod_cast abs_sSurvAbove_le _ _ _

theorem abs_sexcess_le (i : ℕ) : |d.sexcess i| ≤ d.excess i := by
  unfold sexcess excess
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> exact_mod_cast abs_sCapExcess_le _ _ _

theorem wait_nonneg (i : ℕ) (h : d.W i ≤ d.V i) : 0 ≤ d.wait i :=
  sub_nonneg.mpr (surv_anti i h)

theorem wait_eq_zero_of_eq (i : ℕ) (h : d.W i = d.V i) : d.wait i = 0 := by
  unfold wait; rw [h]; ring

theorem swait_eq_zero_of_eq (i : ℕ) (h : d.W i = d.V i) : d.swait i = 0 := by
  unfold swait; rw [h]; ring

/-- Signed conservation at pass `i`: forwarded, waiting and permanent signed survivors and the
signed excess carry the arriving signed total. -/
theorem signed_split (i : ℕ) :
    d.sfwd i + d.swait i + d.sperm i + d.sexcess i = d.signed i := by
  have h := pass_signed_eq (d.u i) (d.w i) (d.uF i) (d.wF i) (d.L i) (d.K i)
  have h' : d.ssurv i 0 + d.sexcess i = d.signed i := by
    unfold ssurv sexcess signed A F
    exact_mod_cast h
  unfold sfwd swait sperm
  linarith

/-- The raw means: `μ_u ≤ mass / N`, and so on. -/
theorem mean_le_mass (i : ℕ) :
    (meanQ (d.u i) : ℝ) ≤ d.mass i / d.N i ∧ (meanQ (d.w i) : ℝ) ≤ d.mass i / d.N i := by
  rw [meanQ_cast, meanQ_cast]
  unfold mass N
  constructor <;> refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _) <;>
    refine sum_le_sum fun c _ => ?_ <;> simp

theorem cmean_le_cmass (i : ℕ) :
    (meanQ (d.uF i) : ℝ) ≤ d.cmass i / d.N i ∧ (meanQ (d.wF i) : ℝ) ≤ d.cmass i / d.N i := by
  rw [meanQ_cast, meanQ_cast]
  unfold cmass N
  constructor <;> refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _) <;>
    refine sum_le_sum fun c _ => ?_ <;> simp

theorem N_mul_means (i : ℕ) :
    d.N i * ((meanQ (d.u i) : ℝ) - meanQ (d.w i) + ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))) =
      d.signed i := by
  rw [meanQ_cast, meanQ_cast, meanQ_cast, meanQ_cast]
  exact mean_signed_eq (d.u i) (d.w i) (d.uF i) (d.wF i)

theorem abs_cmean_le (i : ℕ) :
    |(meanQ (d.uF i) : ℝ) - meanQ (d.wF i)| ≤ d.cmass i / d.N i := by
  rw [meanQ_cast, meanQ_cast]
  exact abs_mean_sub_le (d.uF i) (d.wF i)

theorem abs_mean_le (i : ℕ) (hN : 0 < d.N i) :
    |(meanQ (d.u i) : ℝ) - meanQ (d.w i)| ≤ (|d.signed i| + d.cmass i) / d.N i := by
  have h1 := d.N_mul_means i
  have h2 := d.abs_cmean_le i
  have e : (meanQ (d.u i) : ℝ) - meanQ (d.w i) =
      d.signed i / d.N i - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i)) := by
    field_simp; linarith
  rw [e, add_div]
  refine (abs_sub _ _).trans (add_le_add ?_ h2)
  rw [abs_div, abs_of_pos hN]

/-- The first moment of the clipped signed deviations: `Σ (|A − μ_A| + |F − μ_F|) ≤ 2 √(N σ)`. -/
theorem dev_core_le (i : ℕ) (hu : (meanQ (d.u i) : ℝ) ≤ d.L i) (hw : (meanQ (d.w i) : ℝ) ≤ d.L i)
    (huF : (meanQ (d.uF i) : ℝ) ≤ d.K i) (hwF : (meanQ (d.wF i) : ℝ) ≤ d.K i) :
    ∑ c, (|(d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))| +
        |(d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))|) ≤
      2 * √(d.N i * (d.var i + d.cvar i)) := by
  have hpt : ∀ c, |(d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))| +
      |(d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))| ≤
      2 * √(((d.u i c : ℝ) - meanQ (d.u i)) ^ 2 + ((d.w i c : ℝ) - meanQ (d.w i)) ^ 2 +
        ((d.uF i c : ℝ) - meanQ (d.uF i)) ^ 2 + ((d.wF i c : ℝ) - meanQ (d.wF i)) ^ 2) := by
    intro c
    have h1 := abs_clipSigned_sub_le (d.u i c) (d.w i c) (d.L i) hu hw
    have h2 := abs_clipSigned_sub_le (d.uF i c) (d.wF i c) (d.K i) huF hwF
    have h4 := abs_four_le ((d.u i c : ℝ) - meanQ (d.u i)) ((d.w i c : ℝ) - meanQ (d.w i))
      ((d.uF i c : ℝ) - meanQ (d.uF i)) ((d.wF i c : ℝ) - meanQ (d.wF i))
    unfold A F
    linarith
  calc _ ≤ ∑ c, 2 * √(((d.u i c : ℝ) - meanQ (d.u i)) ^ 2 + ((d.w i c : ℝ) - meanQ (d.w i)) ^ 2 +
        ((d.uF i c : ℝ) - meanQ (d.uF i)) ^ 2 + ((d.wF i c : ℝ) - meanQ (d.wF i)) ^ 2) :=
        sum_le_sum fun c _ => hpt c
    _ = 2 * ∑ c, √(((d.u i c : ℝ) - meanQ (d.u i)) ^ 2 + ((d.w i c : ℝ) - meanQ (d.w i)) ^ 2 +
        ((d.uF i c : ℝ) - meanQ (d.uF i)) ^ 2 + ((d.wF i c : ℝ) - meanQ (d.wF i)) ^ 2) := by
        rw [mul_sum]
    _ ≤ 2 * √(d.N i * (d.var i + d.cvar i)) := by
        gcongr
        refine (sum_sqrt_le _ fun c => by positivity).trans (le_of_eq ?_)
        have e : d.N i * (d.var i + d.cvar i) = (Fintype.card (d.col i) : ℝ) *
            ∑ c, (((d.u i c : ℝ) - meanQ (d.u i)) ^ 2 + ((d.w i c : ℝ) - meanQ (d.w i)) ^ 2 +
              ((d.uF i c : ℝ) - meanQ (d.uF i)) ^ 2 + ((d.wF i c : ℝ) - meanQ (d.wF i)) ^ 2) := by
          unfold N var cvar sqDev
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
          ring
        rw [e]

/-- **One pass**: if the caps are at least twice the raw means and the main forward cut at least
twice the signed-mean scale, the survivors, their tails at the cuts and the excess are bounded by
the squared deviations and the signed total. -/
theorem pass_bounds (i : ℕ) (hN : 0 < d.N i) (hL : 1 ≤ d.L i) (hK : 1 ≤ d.K i)
    (hcapL : 2 * d.mass i ≤ d.N i * d.L i) (hcapK : 2 * d.cmass i ≤ d.N i * d.K i) :
    d.surv i 0 ≤ 2 * √(d.N i * (d.var i + d.cvar i)) + |d.signed i| ∧
      d.dev i ≤ 2 * √(d.N i * (d.var i + d.cvar i)) + d.N i ∧
      d.excess i ≤ d.var i / (2 * d.L i) + d.cvar i / (2 * d.K i) ∧
      ∑ c, (((d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))) ^ 2 +
        ((d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))) ^ 2) ≤
        2 * (d.var i + d.cvar i) ∧
      ∀ z : ℕ, 0 < z → 2 * (|d.signed i| + d.cmass i) ≤ d.N i * z →
        d.surv i z ≤ (d.var i + d.cvar i) / z := by
  obtain ⟨hu, hw⟩ := d.mean_le_mass i
  obtain ⟨huF, hwF⟩ := d.cmean_le_cmass i
  have hL0 : (0 : ℝ) < d.L i := by exact_mod_cast hL
  have hK0 : (0 : ℝ) < d.K i := by exact_mod_cast hK
  have h2u : 2 * (meanQ (d.u i) : ℝ) ≤ d.L i := by
    have : d.mass i / d.N i ≤ d.L i / 2 := by
      rw [div_le_iff₀ hN]; linarith
    linarith
  have h2w : 2 * (meanQ (d.w i) : ℝ) ≤ d.L i := by
    have : d.mass i / d.N i ≤ d.L i / 2 := by
      rw [div_le_iff₀ hN]; linarith
    linarith
  have h2uF : 2 * (meanQ (d.uF i) : ℝ) ≤ d.K i := by
    have : d.cmass i / d.N i ≤ d.K i / 2 := by
      rw [div_le_iff₀ hN]; linarith
    linarith
  have h2wF : 2 * (meanQ (d.wF i) : ℝ) ≤ d.K i := by
    have : d.cmass i / d.N i ≤ d.K i / 2 := by
      rw [div_le_iff₀ hN]; linarith
    linarith
  have m1 := meanQ_nonneg (d.u i)
  have m2 := meanQ_nonneg (d.w i)
  have m3 := meanQ_nonneg (d.uF i)
  have m4 := meanQ_nonneg (d.wF i)
  have hu' : (meanQ (d.u i) : ℝ) ≤ d.L i := by linarith
  have hw' : (meanQ (d.w i) : ℝ) ≤ d.L i := by linarith
  have huF' : (meanQ (d.uF i) : ℝ) ≤ d.K i := by linarith
  have hwF' : (meanQ (d.wF i) : ℝ) ≤ d.K i := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := pass_survivors_le (d.u i) (d.w i) (d.uF i) (d.wF i) (d.L i) (d.K i) hu' hw' huF' hwF'
    have hs := d.N_mul_means i
    have e : (Fintype.card (d.col i) : ℝ) *
        |(meanQ (d.u i) : ℝ) - meanQ (d.w i) + ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))| =
        |d.signed i| := by
      rw [← hs, abs_mul, abs_of_nonneg (N_nonneg i)]; rfl
    unfold surv A F
    rw [e] at h
    unfold var cvar N
    convert h using 3
    ring_nf
  · have h := d.dev_core_le i hu' hw' huF' hwF'
    unfold dev
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    unfold N at h ⊢
    linarith
  · have h := pass_excess_le (d.u i) (d.w i) (d.uF i) (d.wF i) (d.L i) (d.K i) (by exact_mod_cast hL)
      (by exact_mod_cast hK) h2u h2w h2uF h2wF
    unfold excess var cvar
    exact h
  · calc ∑ c, (((d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))) ^ 2 +
          ((d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))) ^ 2)
        ≤ ∑ c, (2 * (((d.u i c : ℝ) - meanQ (d.u i)) ^ 2 + ((d.w i c : ℝ) - meanQ (d.w i)) ^ 2) +
          2 * (((d.uF i c : ℝ) - meanQ (d.uF i)) ^ 2 + ((d.wF i c : ℝ) - meanQ (d.wF i)) ^ 2)) :=
          sum_le_sum fun c _ => add_le_add (sq_clipSigned_sub_le _ _ _ hu' hw')
            (sq_clipSigned_sub_le _ _ _ huF' hwF')
      _ = 2 * (d.var i + d.cvar i) := by
          unfold var cvar sqDev
          simp only [sum_add_distrib, ← mul_sum]
          ring
  · intro z hz hzsep
    have hz' : (0 : ℝ) < z := by exact_mod_cast hz
    have hcm := d.abs_cmean_le i
    have hm := d.abs_mean_le i hN
    have hsep : (|d.signed i| + d.cmass i) / d.N i ≤ z / 2 := by
      rw [div_le_iff₀ hN]; linarith
    have hcs : d.cmass i / d.N i ≤ (|d.signed i| + d.cmass i) / d.N i :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (d.signed i)]) (N_nonneg i)
    have h := pass_tail_le (d.u i) (d.w i) (d.uF i) (d.wF i) (d.L i) (d.K i) hu' hw' huF' hwF' hz
      (by linarith) (by linarith)
    unfold surv A F var cvar
    convert h using 2
    ring

/-- **The special sources' endpoints against `dev`** (§7.3): for references `a₀`, `f₀` (integers
within `1` of the raw signed means, "rounding to integer reference lengths"), the endpoint
deviations of the four survivor families sliced to any band `(lo, hi]`, summed over the columns, are
at most `6 · dev i`. With `n_b` special bands, the special sources of the next pass therefore have
endpoint deviations at most `6 n_b · dev i` in `arrivals_var_le`. -/
theorem special_dev_le (d : Passes) (i lo hi : ℕ) (a₀ f₀ : ℤ)
    (ha : |(a₀ : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))| ≤ 1)
    (hf : |(f₀ : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))| ≤ 1) :
    ∑ c, (bandDev lo hi (d.A i c) (d.F i c) a₀ f₀ : ℝ) ≤ 6 * d.dev i := by
  unfold dev
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h := bandDev_le lo hi (d.A i c) (d.F i c) a₀ f₀
  have h' : (bandDev lo hi (d.A i c) (d.F i c) a₀ f₀ : ℝ) ≤
      3 * (|(d.A i c : ℝ) - a₀| + |(d.F i c : ℝ) - f₀|) := by
    have : (bandDev lo hi (d.A i c) (d.F i c) a₀ f₀ : ℝ) ≤
        3 * (((d.A i c - a₀).natAbs : ℝ) + ((d.F i c - f₀).natAbs : ℝ)) := by exact_mod_cast h
    simpa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using this
  set μA := (meanQ (d.u i) : ℝ) - meanQ (d.w i)
  set μF := (meanQ (d.uF i) : ℝ) - meanQ (d.wF i)
  have hA : |(d.A i c : ℝ) - a₀| ≤ |(d.A i c : ℝ) - μA| + 1 := by
    calc |(d.A i c : ℝ) - a₀| = |((d.A i c : ℝ) - μA) - ((a₀ : ℝ) - μA)| := by ring_nf
      _ ≤ |(d.A i c : ℝ) - μA| + |(a₀ : ℝ) - μA| := abs_sub _ _
      _ ≤ |(d.A i c : ℝ) - μA| + 1 := by linarith
  have hF : |(d.F i c : ℝ) - f₀| ≤ |(d.F i c : ℝ) - μF| + 1 := by
    calc |(d.F i c : ℝ) - f₀| = |((d.F i c : ℝ) - μF) - ((f₀ : ℝ) - μF)| := by ring_nf
      _ ≤ |(d.F i c : ℝ) - μF| + |(f₀ : ℝ) - μF| := abs_sub _ _
      _ ≤ |(d.F i c : ℝ) - μF| + 1 := by linarith
  have h0 := abs_nonneg ((d.A i c : ℝ) - μA)
  have h0' := abs_nonneg ((d.F i c : ℝ) - μF)
  linarith

/-! ### The induction -/

theorem cvar_eq_zero {i : ℕ} (h : d.cmass i = 0) : d.cvar i = 0 := by
  have h0 : ∀ c, (d.uF i c : ℝ) + d.wF i c = 0 := fun c =>
    (sum_eq_zero_iff_of_nonneg fun c _ => by positivity).mp h c (mem_univ c)
  have hu : ∀ c, d.uF i c = 0 := fun c => by
    have := h0 c; have h1 : (0 : ℝ) ≤ d.uF i c := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ d.wF i c := Nat.cast_nonneg _
    exact_mod_cast (by linarith : (d.uF i c : ℝ) = 0)
  have hw : ∀ c, d.wF i c = 0 := fun c => by
    have := h0 c; have h1 : (0 : ℝ) ≤ d.uF i c := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ d.wF i c := Nat.cast_nonneg _
    exact_mod_cast (by linarith : (d.wF i c : ℝ) = 0)
  unfold cvar sqDev meanQ
  simp [hu, hw]

theorem permSum_succ (i : ℕ) : d.permSum (i + 1) = d.permSum i + (d.perm (i + 1) + d.excess (i + 1)) := by
  unfold permSum
  rw [sum_Icc_succ_top (by omega)]

theorem permSum_zero : d.permSum 0 = 0 := by
  unfold permSum; simp

/-- **Signed conservation over the passes**: the arriving signed total of pass `i + 1` plus the
signed strip still waiting from pass `i` is the first pass's signed total minus the signed
permanent marks of passes `1, …, i`. -/
theorem signed_telescope {m : ℕ} {a : ℕ → ℝ} {κ β E : ℝ} (harr : d.Arrivals m κ β E a) (hfirst : d.W 0 = d.V 0) :
    ∀ i, 1 ≤ i → i < m →
      d.signed (i + 1) + d.swait i =
        d.signed 1 - ∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro h1m
    have h := harr.signed 1 le_rfl h1m
    have hs := d.signed_split 1
    have h0 := swait_eq_zero_of_eq (d := d) 0 hfirst
    simp only [Nat.sub_self] at h
    rw [h0, add_zero] at h
    simp only [Icc_self, sum_singleton]
    linarith
  | succ i hi ih =>
    intro him
    have h := harr.signed (i + 1) (by omega) him
    have hs := d.signed_split (i + 1)
    have ih' := ih (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [sum_Icc_succ_top (by omega)]
    linarith

/-- The invariant of the induction at pass `i`. -/
def Inv (d : Passes) (a aF : ℕ → ℝ) (E Λ Kq : ℝ) (i : ℕ) : Prop :=
  d.mass i ≤ Λ ^ i * a i ∧ d.cmass i ≤ Λ ^ i * aF (i - 1) ∧
    d.var i + d.cvar i ≤ Kq * Λ ^ i * a i ∧ |d.signed i| ≤ Λ ^ i * a (i + 1) ∧
    d.wait (i - 1) ≤ Λ ^ i * a (i + 1) ∧ d.permSum (i - 1) ≤ Λ ^ i * E

section Step

variable {m : ℕ} {a aF : ℕ → ℝ} {E ρ κ β Λ : ℝ}

/-- A uniform centering estimate is sufficient for the scaled induction. -/
theorem Arrivals.scaled (harr : d.Arrivals m κ β E) (hβ : 0 ≤ β)
    (hrel : d.Relations m a aF E ρ) : d.Arrivals m κ β E a where
  mass := harr.mass
  comp := harr.comp
  signed := harr.signed
  cvar := harr.cvar
  var i hi hm := (harr.var i hi hm).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (hrel.floor i (by omega) (by omega)) hβ) _)

theorem sqrt_le_of_le {x X y : ℝ} (hX : 1 ≤ X) (hy : 0 ≤ y) (h : x ≤ X * y ^ 2) :
    √x ≤ X * y := by
  have hXy : 0 ≤ X * y := by positivity
  calc √x ≤ √((X * y) ^ 2) := Real.sqrt_le_sqrt (h.trans (by nlinarith [sq_nonneg y]))
    _ = X * y := Real.sqrt_sq hXy

theorem lossK_ge {κ ρ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) :
    1 ≤ lossK κ ρ β ∧ κ * ρ + β ≤ ρ * lossK κ ρ β ∧ 1 ≤ ρ * lossK κ ρ β ∧
      κ + 2 * β + 1 ≤ lossK κ ρ β := by
  unfold lossK
  have h1 : 0 ≤ κ * ρ := mul_nonneg hκ (by linarith)
  have h2 : 0 ≤ κ * ρ * ρ := mul_nonneg h1 (by linarith)
  have h3 : 0 ≤ β * ρ := mul_nonneg hβ (by linarith)
  have h4 : β ≤ β * ρ := le_mul_of_one_le_right hβ hρ
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem coef_le {κ β P Kq Λ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hP : 0 ≤ P)
    (hKκ : κ + 2 * β + 1 ≤ Kq) (h5 : 5 * P + 2 ≤ Λ) :
    κ * (5 * P + 2) + 2 * β ≤ Kq * Λ := by
  have hpos : 0 ≤ 5 * P + 2 := by linarith
  have hK : 0 ≤ Kq := by linarith
  calc κ * (5 * P + 2) + 2 * β ≤ (κ + 2 * β + 1) * (5 * P + 2) := by nlinarith [mul_nonneg hβ hP]
    _ ≤ Kq * (5 * P + 2) := mul_le_mul_of_nonneg_right hKκ hpos
    _ ≤ Kq * Λ := mul_le_mul_of_nonneg_left h5 hK

/-- **The estimates at one pass**, from the invariant: survivors, endpoint deviations, excess, the
paired squared deviations, and the tails beyond the main forward cut. -/
theorem pass_est (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hrel : d.Relations m a aF E ρ)
    (harr : d.Arrivals m κ β E a) (hcomp1 : d.cmass 1 = 0) (hΛ : 2 ≤ Λ)
    (hdom : d.Dominated m a aF Λ) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    (hinv : Inv d a aF E Λ (lossK κ ρ β) i) :
    0 < d.N i ∧
      d.surv i 0 ≤ (2 * ρ * lossK κ ρ β + 1) * Λ ^ i * a (i + 1) ∧
      d.dev i ≤ 3 * ρ * lossK κ ρ β * Λ ^ i * a (i + 1) ∧
      d.excess i ≤ ρ * lossK κ ρ β * Λ ^ i * E ∧
      ∑ c, (((d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))) ^ 2 +
        ((d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))) ^ 2) ≤
        2 * (lossK κ ρ β * Λ ^ i * a i) ∧
      (i < m → ∀ z : ℕ, d.Wm i ≤ z → d.surv i z ≤ lossK κ ρ β * Λ ^ i * a i / z) ∧
      (∀ z : ℕ, 0 < z → 2 * Λ ^ i * (a (i + 1) + aF (i - 1)) ≤ d.N i * z →
        d.surv i z ≤ lossK κ ρ β * Λ ^ i * a i / z) := by
  have hcm0 : i < 2 → d.cmass i = 0 := fun h => by
    obtain rfl : i = 1 := by omega
    exact hcomp1
  have hcv0 : i < 2 → d.cvar i = 0 := fun h => cvar_eq_zero (hcm0 h)
  obtain ⟨hmass, hcm, hvar, hsig, -, -⟩ := hinv
  obtain ⟨Kq, hKq⟩ : ∃ K, K = lossK κ ρ β := ⟨_, rfl⟩
  rw [← hKq] at hvar ⊢
  have hρ := hrel.rho
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨hKq1, hKρ, hρK, -⟩ := lossK_ge hκ hβ hρ
  rw [← hKq] at hKq1 hKρ hρK
  have hΛ1 : 1 ≤ Λ ^ i := one_le_pow₀ (by linarith)
  have hΛ0 : 0 ≤ Λ ^ i := by linarith
  have hE := hrel.pos
  have hai : E ≤ a i := hrel.floor i hi (by omega)
  have hai1 : E ≤ a (i + 1) := hrel.floor (i + 1) (by omega) (by omega)
  have ha0 : 0 < a i := lt_of_lt_of_le hE hai
  have ha10 : 0 < a (i + 1) := lt_of_lt_of_le hE hai1
  have hLK := hrel.capPos i hi him
  have hL1 : (1 : ℝ) ≤ d.L i := by exact_mod_cast hLK.1
  have hK1 : (1 : ℝ) ≤ d.K i := by exact_mod_cast hLK.2
  have hcap := hdom.cap i hi him
  have hΛa : 0 < Λ ^ i * a i := mul_pos (by linarith) ha0
  have hN : 0 < d.N i := by
    rcases (N_nonneg (d := d) i).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hcap
      linarith
  -- the caps exceed twice the means
  have hcapL : 2 * d.mass i ≤ d.N i * d.L i := by linarith
  have hcapK : 2 * d.cmass i ≤ d.N i * d.K i := by
    rcases Nat.lt_or_ge i 2 with h | h
    · rw [hcm0 h]; have := mul_nonneg (N_nonneg (d := d) i) (by linarith : (0 : ℝ) ≤ d.K i)
      linarith
    · have := hdom.ccap i h him
      linarith
  obtain ⟨hsurv, hdev, hex, hsq, htail⟩ := d.pass_bounds i hN hLK.1 hLK.2 hcapL hcapK
  -- the square root
  have hρKΛ : 1 ≤ ρ * Kq * Λ ^ i := one_le_mul_of_one_le_of_one_le (by linarith) hΛ1
  have hsqrt : √(d.N i * (d.var i + d.cvar i)) ≤ ρ * Kq * Λ ^ i * a (i + 1) := by
    refine sqrt_le_of_le hρKΛ ha10.le ?_
    have hcs := hrel.cs i hi him
    have hKΛ : 0 ≤ Kq * Λ ^ i := mul_nonneg (by linarith) hΛ0
    calc d.N i * (d.var i + d.cvar i) ≤ d.N i * (Kq * Λ ^ i * a i) :=
          mul_le_mul_of_nonneg_left hvar (N_nonneg i)
      _ = Kq * Λ ^ i * (d.N i * a i) := by ring
      _ ≤ Kq * Λ ^ i * (ρ * a (i + 1) ^ 2) := mul_le_mul_of_nonneg_left hcs hKΛ
      _ = ρ * Kq * Λ ^ i * a (i + 1) ^ 2 := by ring
  -- the columns: `N_i ≤ ρ a_{i+1}`
  have hNa : d.N i ≤ ρ * a (i + 1) := by
    have hcs := hrel.cs i hi him
    have hanti := hrel.anti i hi him
    have : d.N i * a i ≤ ρ * a (i + 1) * a i :=
      calc d.N i * a i ≤ ρ * a (i + 1) ^ 2 := hcs
        _ = ρ * a (i + 1) * a (i + 1) := by ring
        _ ≤ ρ * a (i + 1) * a i := mul_le_mul_of_nonneg_left hanti (mul_nonneg hρ0 ha10.le)
    exact le_of_mul_le_mul_right this ha0
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc d.surv i 0 ≤ 2 * √(d.N i * (d.var i + d.cvar i)) + |d.signed i| := hsurv
      _ ≤ 2 * (ρ * Kq * Λ ^ i * a (i + 1)) + Λ ^ i * a (i + 1) := by linarith
      _ = (2 * ρ * Kq + 1) * Λ ^ i * a (i + 1) := by ring
  · have h1 : ρ * a (i + 1) ≤ ρ * Kq * Λ ^ i * a (i + 1) := by
      have h1 : 1 ≤ Kq * Λ ^ i := one_le_mul_of_one_le_of_one_le hKq1 hΛ1
      have h2 : 0 ≤ ρ * a (i + 1) := mul_nonneg hρ0 ha10.le
      calc ρ * a (i + 1) = ρ * a (i + 1) * 1 := (mul_one _).symm
        _ ≤ ρ * a (i + 1) * (Kq * Λ ^ i) := mul_le_mul_of_nonneg_left h1 h2
        _ = ρ * Kq * Λ ^ i * a (i + 1) := by ring
    calc d.dev i ≤ 2 * √(d.N i * (d.var i + d.cvar i)) + d.N i := hdev
      _ ≤ 2 * (ρ * Kq * Λ ^ i * a (i + 1)) + ρ * Kq * Λ ^ i * a (i + 1) := by linarith
      _ = 3 * ρ * Kq * Λ ^ i * a (i + 1) := by ring
  · -- the excess
    have h1 : d.var i / (2 * d.L i) ≤ ρ * Kq * Λ ^ i * E / 2 := by
      have hv : d.var i ≤ Kq * Λ ^ i * a i := by linarith [cvar_nonneg (d := d) i]
      have hcapE : a i ≤ ρ * d.L i * E := hrel.cap i hi him
      rw [div_le_iff₀ (by linarith)]
      calc d.var i ≤ Kq * Λ ^ i * a i := hv
        _ ≤ Kq * Λ ^ i * (ρ * d.L i * E) :=
            mul_le_mul_of_nonneg_left hcapE (mul_nonneg (by linarith) hΛ0)
        _ = ρ * Kq * Λ ^ i * E / 2 * (2 * d.L i) := by ring
    have hstuff : 0 ≤ (κ * ρ * Λ ^ i + β) * E :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hκ hρ0) hΛ0) hβ) hE.le
    have h2 : d.cvar i / (2 * d.K i) ≤ (κ * ρ * Λ ^ i + β) * E / 2 := by
      rw [div_le_iff₀ (by linarith)]
      rcases Nat.lt_or_ge i 2 with h | h
      · rw [hcv0 h]
        have : 0 ≤ (κ * ρ * Λ ^ i + β) * E / 2 * (2 * d.K i) :=
          mul_nonneg (by linarith) (by linarith)
        exact this
      · have hc := harr.cvar i h him
        have hcomp := hrel.comp i h him
        have e1 : κ * d.cmass i ≤ κ * (Λ ^ i * aF (i - 1)) := mul_le_mul_of_nonneg_left hcm hκ
        have e2 : κ * (Λ ^ i * aF (i - 1)) ≤ κ * (Λ ^ i * (ρ * d.K i * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hΛ0) hκ
        have e3 : β * E ≤ β * E * d.K i := le_mul_of_one_le_right (mul_nonneg hβ hE.le) hK1
        calc d.cvar i ≤ κ * d.cmass i + β * E := hc
          _ ≤ κ * (Λ ^ i * (ρ * d.K i * E)) + β * E * d.K i := by linarith
          _ = (κ * ρ * Λ ^ i + β) * E / 2 * (2 * d.K i) := by ring
    have h3 : (κ * ρ * Λ ^ i + β) * E ≤ ρ * Kq * Λ ^ i * E := by
      have e1 : β ≤ β * Λ ^ i := le_mul_of_one_le_right hβ hΛ1
      have e2 : κ * ρ * Λ ^ i + β ≤ (κ * ρ + β) * Λ ^ i := by linarith
      have e3 : (κ * ρ + β) * Λ ^ i ≤ ρ * Kq * Λ ^ i := mul_le_mul_of_nonneg_right hKρ hΛ0
      exact mul_le_mul_of_nonneg_right (e2.trans e3) hE.le
    calc d.excess i ≤ d.var i / (2 * d.L i) + d.cvar i / (2 * d.K i) := hex
      _ ≤ ρ * Kq * Λ ^ i * E / 2 + (κ * ρ * Λ ^ i + β) * E / 2 := add_le_add h1 h2
      _ ≤ ρ * Kq * Λ ^ i * E := by linarith
  · calc _ ≤ 2 * (d.var i + d.cvar i) := hsq
      _ ≤ 2 * (Kq * Λ ^ i * a i) := by linarith
  · intro him' z hz
    have hWm := hrel.cutPos i hi him'
    have hz1 : 0 < z := by omega
    have hsep := hdom.sep i hi him'
    have hzr : (d.Wm i : ℝ) ≤ z := by exact_mod_cast hz
    have hsig2 : 2 * (|d.signed i| + d.cmass i) ≤ 2 * Λ ^ i * (a (i + 1) + aF (i - 1)) := by
      have : |d.signed i| + d.cmass i ≤ Λ ^ i * a (i + 1) + Λ ^ i * aF (i - 1) := add_le_add hsig hcm
      linarith
    have hzsep : 2 * (|d.signed i| + d.cmass i) ≤ d.N i * z :=
      calc _ ≤ 2 * Λ ^ i * (a (i + 1) + aF (i - 1)) := hsig2
        _ ≤ d.N i * d.Wm i := hsep
        _ ≤ d.N i * z := mul_le_mul_of_nonneg_left hzr (N_nonneg i)
    have h := htail z hz1 hzsep
    have hz' : (0 : ℝ) < z := by exact_mod_cast hz1
    calc d.surv i z ≤ (d.var i + d.cvar i) / z := h
      _ ≤ Kq * Λ ^ i * a i / z := div_le_div_of_nonneg_right hvar hz'.le
  · intro z hz1 hzs
    have hsig2 : 2 * (|d.signed i| + d.cmass i) ≤ 2 * Λ ^ i * (a (i + 1) + aF (i - 1)) := by
      have : |d.signed i| + d.cmass i ≤ Λ ^ i * a (i + 1) + Λ ^ i * aF (i - 1) := add_le_add hsig hcm
      linarith
    have h := htail z hz1 (hsig2.trans hzs)
    have hz' : (0 : ℝ) < z := by exact_mod_cast hz1
    calc d.surv i z ≤ (d.var i + d.cvar i) / z := h
      _ ≤ Kq * Λ ^ i * a i / z := div_le_div_of_nonneg_right hvar hz'.le


theorem loss_ge {κ ρ β y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) (hy : 0 ≤ y₁)
    (hv : 0 ≤ v₁) (hg : 0 ≤ g₀) :
    5 * ρ * lossK κ ρ β + 2 + g₀ ≤ loss κ ρ β y₁ v₁ g₀ ∧ y₁ ≤ loss κ ρ β y₁ v₁ g₀ ∧
      v₁ ≤ loss κ ρ β y₁ v₁ g₀ ∧ 2 ≤ loss κ ρ β y₁ v₁ g₀ := by
  have := (lossK_ge hκ hβ hρ).2.2
  unfold loss
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The invariant holds at the first pass. -/
theorem inv_one {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hm : 1 ≤ m) (hrel : d.Relations m a aF E ρ) (h1 : d.FirstPass a E y₁ v₁ g₀)
    (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ) : Inv d a aF E Λ (lossK κ ρ β) 1 := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := loss_ge hκ hβ hrel.rho hy hv hg
  obtain ⟨hK1, -, hρK, -⟩ := lossK_ge hκ hβ hrel.rho
  have hE := hrel.pos
  have ha1 : E ≤ a 1 := hrel.floor 1 le_rfl (by omega)
  have ha2 : E ≤ a 2 := hrel.floor 2 (by omega) (by omega)
  have hw0 := wait_eq_zero_of_eq (d := d) 0 hrel.first
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc d.mass 1 ≤ y₁ * a 1 := h1.mass
      _ ≤ Λ ^ 1 * a 1 := by rw [pow_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [h1.comp]; have := hrel.compNonneg 0; simp only [Nat.sub_self]
    exact mul_nonneg (by rw [pow_one]; linarith) this
  · rw [cvar_eq_zero h1.comp, add_zero]
    calc d.var 1 ≤ v₁ * a 1 := h1.var
      _ ≤ lossK κ ρ β * Λ ^ 1 * a 1 := by
          rw [pow_one]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have : v₁ ≤ Λ := hl3.trans hΛ
          have : Λ ≤ lossK κ ρ β * Λ := le_mul_of_one_le_left (by linarith) hK1
          linarith
  · calc |d.signed 1| ≤ g₀ * E := h1.drift
      _ ≤ Λ ^ 1 * a (1 + 1) := by
          rw [pow_one]
          exact mul_le_mul (by linarith) ha2 hE.le (by linarith)
  · simp only [Nat.sub_self, hw0]
    have : 0 ≤ Λ ^ 1 := by rw [pow_one]; linarith
    exact mul_nonneg this (by linarith)
  · simp only [Nat.sub_self, permSum_zero]
    have : 0 ≤ Λ ^ 1 := by rw [pow_one]; linarith
    exact mul_nonneg this hE.le

/-- **One step of the induction**: the invariant at pass `i < m` gives it at pass `i + 1`. -/
theorem inv_step {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hrel : d.Relations m a aF E ρ) (harr : d.Arrivals m κ β E a)
    (h1 : d.FirstPass a E y₁ v₁ g₀) (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ)
    (hdom : d.Dominated m a aF Λ) {i : ℕ} (hi : 1 ≤ i) (him : i < m)
    (hinv : Inv d a aF E Λ (lossK κ ρ β) i) : Inv d a aF E Λ (lossK κ ρ β) (i + 1) := by
  obtain ⟨hl1, -, -, hl4⟩ := loss_ge hκ hβ hrel.rho hy hv hg
  have hΛ2 : 2 ≤ Λ := hl4.trans hΛ
  obtain ⟨hN, hs0, hdev, hex, -, htail, -⟩ :=
    pass_est hκ hβ hrel harr h1.comp hΛ2 hdom hi him.le hinv
  have htail := htail him
  obtain ⟨hmass, hcm, hvar, hsig, hwp, hps⟩ := hinv
  obtain ⟨Kq, hKq⟩ : ∃ K, K = lossK κ ρ β := ⟨_, rfl⟩
  rw [← hKq] at hvar hs0 hdev hex htail hl1 ⊢
  have hρ := hrel.rho
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨hKq1, -, hρK, hKκ⟩ := lossK_ge hκ hβ hρ
  rw [← hKq] at hKq1 hρK hKκ
  have hΛ1 : 1 ≤ Λ ^ i := one_le_pow₀ (by linarith)
  have hΛ0 : 0 ≤ Λ ^ i := by linarith
  have hΛs : Λ ^ (i + 1) = Λ * Λ ^ i := by rw [pow_succ]; ring
  have hE := hrel.pos
  have hai : E ≤ a i := hrel.floor i hi (by omega)
  have hai1 : E ≤ a (i + 1) := hrel.floor (i + 1) (by omega) (by omega)
  have hai2 : E ≤ a (i + 2) := hrel.floor (i + 2) (by omega) (by omega)
  have ha0 : 0 < a i := lt_of_lt_of_le hE hai
  obtain ⟨hcWm, hcWV⟩ := hrel.cuts i
  have hWm1 : (1 : ℝ) ≤ d.Wm i := by exact_mod_cast hrel.cutPos i hi him
  have hW1 : (1 : ℝ) ≤ d.W i := le_trans hWm1 (by exact_mod_cast hcWm)
  have hV1 : (1 : ℝ) ≤ d.V i := le_trans hW1 (by exact_mod_cast hcWV)
  have hKa : 0 ≤ Kq * Λ ^ i := mul_nonneg (by linarith) hΛ0
  -- the tails at the three cuts
  have tW : d.surv i (d.W i) ≤ Kq * Λ ^ i * a i / d.W i := htail _ hcWm
  have tV : d.surv i (d.V i) ≤ Kq * Λ ^ i * a i / d.V i := htail _ (hcWm.trans hcWV)
  have tWm : d.surv i (d.Wm i) ≤ Kq * Λ ^ i * a i / d.Wm i := htail _ le_rfl
  have hdiv : ∀ {x y z : ℝ}, 0 < x → y ≤ ρ * x * z → Kq * Λ ^ i * y / x ≤ ρ * Kq * Λ ^ i * z := by
    intro x y z hx h
    rw [div_le_iff₀ hx]
    calc Kq * Λ ^ i * y ≤ Kq * Λ ^ i * (ρ * x * z) := mul_le_mul_of_nonneg_left h hKa
      _ = ρ * Kq * Λ ^ i * z * x := by ring
  -- the waiting strip leaving pass `i`
  have hwait : d.wait i ≤ ρ * Kq * Λ ^ i * a (i + 2) := by
    rcases Nat.lt_or_ge (i + 2) (m + 1) with h | h
    · have hr := hrel.wait i hi (by omega)
      calc d.wait i ≤ d.surv i (d.W i) := by unfold wait; linarith [surv_nonneg (d := d) i (d.V i)]
        _ ≤ Kq * Λ ^ i * a i / d.W i := tW
        _ ≤ ρ * Kq * Λ ^ i * a (i + 2) := hdiv (by linarith) hr
    · have : i = m - 1 := by omega
      rw [this, wait_eq_zero_of_eq _ hrel.penult, ← this]
      exact mul_nonneg (mul_nonneg (mul_nonneg hρ0 (by linarith)) hΛ0) (by linarith)
  have hperm : d.perm i ≤ ρ * Kq * Λ ^ i * E := by
    unfold perm
    exact tV.trans (hdiv (by linarith) (hrel.ret i hi him))
  have hcm1 : d.cmass (i + 1) ≤ ρ * Kq * Λ ^ i * aF i := by
    rw [harr.comp i hi him]
    calc d.surv i (d.Wm i) - d.surv i (d.W i) ≤ d.surv i (d.Wm i) := by
          linarith [surv_nonneg (d := d) i (d.W i)]
      _ ≤ Kq * Λ ^ i * a i / d.Wm i := tWm
      _ ≤ ρ * Kq * Λ ^ i * aF i := hdiv (by linarith) (hrel.split i hi him)
  -- marks arriving at pass `i + 1`
  have hfwd : d.fwd i ≤ d.surv i 0 := by unfold fwd; linarith [surv_nonneg (d := d) i (d.W i)]
  have hmc : d.mass (i + 1) + d.cmass (i + 1) ≤ (2 * ρ * Kq + 2) * Λ ^ i * a (i + 1) := by
    rw [harr.mass i hi him]
    calc d.fwd i + d.wait (i - 1) ≤ (2 * ρ * Kq + 1) * Λ ^ i * a (i + 1) + Λ ^ i * a (i + 1) :=
          add_le_add (hfwd.trans hs0) hwp
      _ = (2 * ρ * Kq + 2) * Λ ^ i * a (i + 1) := by ring
  -- permanent marks through pass `i`
  have hps1 : d.permSum i ≤ (1 + 2 * ρ * Kq) * Λ ^ i * E := by
    have e : d.permSum i = d.permSum (i - 1) + (d.perm i + d.excess i) := by
      have := permSum_succ (d := d) (i - 1)
      rwa [Nat.sub_add_cancel hi] at this
    rw [e]
    calc d.permSum (i - 1) + (d.perm i + d.excess i)
        ≤ Λ ^ i * E + (ρ * Kq * Λ ^ i * E + ρ * Kq * Λ ^ i * E) := by
          linarith
      _ = (1 + 2 * ρ * Kq) * Λ ^ i * E := by ring
  have hΛge : 5 * ρ * Kq + 2 + g₀ ≤ Λ := hl1.trans hΛ
  have hmono : ∀ {x y : ℝ}, 0 ≤ y → x ≤ Λ → x * Λ ^ i * y ≤ Λ ^ (i + 1) * y := by
    intro x y hy hx
    rw [hΛs]
    have : x * Λ ^ i ≤ Λ * Λ ^ i := mul_le_mul_of_nonneg_right hx hΛ0
    exact mul_le_mul_of_nonneg_right this hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (I1) the main arrivals
    have := cmass_nonneg (d := d) (i + 1)
    have h := hmono (x := 2 * ρ * Kq + 2) (y := a (i + 1)) (by linarith) (by linarith)
    linarith
  · -- (I2) the companion's arrivals
    simp only [Nat.add_sub_cancel]
    have h := hmono (x := ρ * Kq) (y := aF i) (hrel.compNonneg i) (by linarith)
    calc d.cmass (i + 1) ≤ ρ * Kq * Λ ^ i * aF i := hcm1
      _ ≤ Λ ^ (i + 1) * aF i := h
  · -- (I6) the squared deviations of the arrivals
    have hv1 := harr.var (i + 1) (by omega) (by omega)
    have hv2 := harr.cvar (i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hv1
    have hβE : β * E ≤ β * a (i + 1) := mul_le_mul_of_nonneg_left hai1 hβ
    have hβa : β * a (i + 1) ≤ β * Λ ^ i * a (i + 1) := by
      calc β * a (i + 1) = β * 1 * a (i + 1) := by ring
        _ ≤ β * Λ ^ i * a (i + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ1 hβ) (by linarith)
    have hsum : d.var (i + 1) + d.cvar (i + 1) ≤
        κ * (d.mass (i + 1) + d.cmass (i + 1)) + κ * d.dev i + 2 * (β * a (i + 1)) := by
      linarith
    have hκm : κ * (d.mass (i + 1) + d.cmass (i + 1)) ≤
        κ * ((2 * ρ * Kq + 2) * Λ ^ i * a (i + 1)) := mul_le_mul_of_nonneg_left hmc hκ
    have hκd : κ * d.dev i ≤ κ * (3 * ρ * Kq * Λ ^ i * a (i + 1)) :=
      mul_le_mul_of_nonneg_left hdev hκ
    have hcoef : κ * (5 * (ρ * Kq) + 2) + 2 * β ≤ Kq * Λ :=
      coef_le hκ hβ (by linarith) hKκ (by linarith)
    have ha1 : 0 ≤ Λ ^ i * a (i + 1) := mul_nonneg hΛ0 (by linarith)
    calc d.var (i + 1) + d.cvar (i + 1)
        ≤ κ * ((2 * ρ * Kq + 2) * Λ ^ i * a (i + 1)) + κ * (3 * ρ * Kq * Λ ^ i * a (i + 1)) +
            2 * (β * Λ ^ i * a (i + 1)) := by linarith
      _ = (κ * (5 * (ρ * Kq) + 2) + 2 * β) * (Λ ^ i * a (i + 1)) := by ring
      _ ≤ (Kq * Λ) * (Λ ^ i * a (i + 1)) := mul_le_mul_of_nonneg_right hcoef ha1
      _ = Kq * Λ ^ (i + 1) * a (i + 1) := by rw [hΛs]; ring
  · -- (I3) the signed total, by conservation
    have htel := signed_telescope harr hrel.first i hi him
    have hsw := abs_swait_le (d := d) i hcWV
    have hsum : |∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j)| ≤ d.permSum i := by
      unfold permSum
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (abs_add_le _ _).trans ?_
      have := abs_sexcess_le (d := d) j
      have := abs_sperm_le (d := d) j
      linarith
    have hsig1 : |d.signed (i + 1)| ≤ g₀ * E + d.wait i + d.permSum i := by
      have e : d.signed (i + 1) = d.signed 1 - ∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j) -
          d.swait i := by linarith
      rw [e]
      have := h1.drift
      calc |d.signed 1 - ∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j) - d.swait i|
          ≤ |d.signed 1| + |∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j)| + |d.swait i| := by
            have h1 := abs_sub (d.signed 1 - ∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j)) (d.swait i)
            have h2 := abs_sub (d.signed 1) (∑ j ∈ Icc 1 i, (d.sexcess j + d.sperm j))
            linarith
        _ ≤ g₀ * E + d.permSum i + d.wait i := by linarith
        _ = g₀ * E + d.wait i + d.permSum i := by ring
    have hE2 : E ≤ a (i + 1 + 1) := hai2
    have hgE : g₀ * E ≤ g₀ * Λ ^ i * a (i + 2) := by
      calc g₀ * E ≤ g₀ * a (i + 2) := mul_le_mul_of_nonneg_left hai2 hg
        _ = g₀ * 1 * a (i + 2) := by ring
        _ ≤ g₀ * Λ ^ i * a (i + 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ1 hg) (by linarith)
    have hpE : (1 + 2 * ρ * Kq) * Λ ^ i * E ≤ (1 + 2 * ρ * Kq) * Λ ^ i * a (i + 2) :=
      mul_le_mul_of_nonneg_left hai2 (mul_nonneg (by linarith) hΛ0)
    have h := hmono (x := g₀ + 1 + 3 * ρ * Kq) (y := a (i + 2)) (by linarith) (by linarith)
    calc |d.signed (i + 1)| ≤ g₀ * E + d.wait i + d.permSum i := hsig1
      _ ≤ g₀ * Λ ^ i * a (i + 2) + ρ * Kq * Λ ^ i * a (i + 2) +
            (1 + 2 * ρ * Kq) * Λ ^ i * a (i + 2) := by linarith
      _ = (g₀ + 1 + 3 * ρ * Kq) * Λ ^ i * a (i + 2) := by ring
      _ ≤ Λ ^ (i + 1) * a (i + 2) := h
      _ = Λ ^ (i + 1) * a (i + 1 + 1) := rfl
  · -- (I4) the waiting strip
    simp only [Nat.add_sub_cancel]
    have h := hmono (x := ρ * Kq) (y := a (i + 2)) (by linarith) (by linarith)
    calc d.wait i ≤ ρ * Kq * Λ ^ i * a (i + 2) := hwait
      _ ≤ Λ ^ (i + 1) * a (i + 2) := h
  · -- (I5) the permanent marks so far
    simp only [Nat.add_sub_cancel]
    have h := hmono (x := 1 + 2 * ρ * Kq) (y := E) hE.le (by linarith)
    exact hps1.trans h

/-- The invariant holds at every pass. -/
theorem inv_all {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hm : 1 ≤ m) (hrel : d.Relations m a aF E ρ) (harr : d.Arrivals m κ β E a)
    (h1 : d.FirstPass a E y₁ v₁ g₀) (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ)
    (hdom : d.Dominated m a aF Λ) : ∀ i, 1 ≤ i → i ≤ m → Inv d a aF E Λ (lossK κ ρ β) i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; exact inv_one hκ hβ hy hv hg hm hrel h1 hΛ
  | succ i hi ih =>
    intro him
    exact inv_step hκ hβ hy hv hg hrel harr h1 hΛ hdom hi (by omega) (ih (by omega))


/-- **The final pass**: pass `m` returns everything (`V m = 0`), so with every strip rejoined the
permanent marks of all `m` passes number at most `Λ^{m+1} E`. -/
theorem permanent_le {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hm : 1 ≤ m) (hrel : d.Relations m a aF E ρ) (harr : d.Arrivals m κ β E a)
    (h1 : d.FirstPass a E y₁ v₁ g₀) (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ)
    (hdom : d.Dominated m a aF Λ) : d.permSum m ≤ Λ ^ (m + 1) * E := by
  obtain ⟨hl1, -, -, hl4⟩ := loss_ge hκ hβ hrel.rho hy hv hg
  have hΛ2 : 2 ≤ Λ := hl4.trans hΛ
  have hinv := inv_all hκ hβ hy hv hg hm hrel harr h1 hΛ hdom m hm le_rfl
  obtain ⟨-, hs0, -, hex, -, -, -⟩ := pass_est hκ hβ hrel harr h1.comp hΛ2 hdom hm le_rfl hinv
  obtain ⟨-, -, -, -, -, hps⟩ := hinv
  obtain ⟨Kq, hKq⟩ : ∃ K, K = lossK κ ρ β := ⟨_, rfl⟩
  rw [← hKq] at hs0 hex hl1
  obtain ⟨-, -, hρK, -⟩ := lossK_ge hκ hβ hrel.rho
  rw [← hKq] at hρK
  have hΛ0 : 0 ≤ Λ ^ m := pow_nonneg (by linarith) m
  have hE := hrel.pos
  have hperm : d.perm m = d.surv m 0 := by unfold perm; rw [hrel.final]
  have e : d.permSum m = d.permSum (m - 1) + (d.perm m + d.excess m) := by
    have := permSum_succ (d := d) (m - 1)
    rwa [Nat.sub_add_cancel hm] at this
  rw [e, hperm]
  rw [hrel.last] at hs0
  calc d.permSum (m - 1) + (d.surv m 0 + d.excess m)
      ≤ Λ ^ m * E + ((2 * ρ * Kq + 1) * Λ ^ m * E + ρ * Kq * Λ ^ m * E) := by linarith
    _ = (3 * (ρ * Kq) + 2) * (Λ ^ m * E) := by ring
    _ ≤ Λ * (Λ ^ m * E) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hΛ0 hE.le)
    _ = Λ ^ (m + 1) * E := by rw [pow_succ]; ring

/-- **Lemma "Signed induction"**, with explicit losses (§7.3): for every pass `1 ≤ i ≤ m`,
* the marks arriving at pass `i` (main and companion) are at most `2 Λ^i a_i`;
* their centered squared deviations are at most `K Λ^i a_i`, `K = lossK κ ρ β`;
* the signed total arriving at pass `i` is at most `Λ^i a_{i+1}`;
* the strip waiting from pass `i < m` (it rejoins at `i + 2`) has at most `Λ^{i+1} a_{i+2}` marks;
* the permanent marks of passes `1, …, i` are at most `Λ^{i+1} E`;
* the paired estimates: `Σ((A − μ_A)² + (F − μ_F)²) ≤ 2K Λ^i a_i` and
  `Σ(|A − μ_A| + |F − μ_F| + 1) + N_i|μ_A + μ_F| ≤ 4ρK Λ^i a_{i+1}` (`N_i(μ_A + μ_F)` is the signed
  total). -/
theorem signed_induction {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hm : 1 ≤ m) (hrel : d.Relations m a aF E ρ) (harr : d.Arrivals m κ β E a)
    (h1 : d.FirstPass a E y₁ v₁ g₀) (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ)
    (hdom : d.Dominated m a aF Λ) :
    ∀ i, 1 ≤ i → i ≤ m →
      d.mass i + d.cmass i ≤ 2 * Λ ^ i * a i ∧
      d.var i + d.cvar i ≤ lossK κ ρ β * Λ ^ i * a i ∧
      |d.signed i| ≤ Λ ^ i * a (i + 1) ∧
      (i < m → d.wait i ≤ Λ ^ (i + 1) * a (i + 2)) ∧
      d.permSum i ≤ Λ ^ (i + 1) * E ∧
      ∑ c, (((d.A i c : ℝ) - ((meanQ (d.u i) : ℝ) - meanQ (d.w i))) ^ 2 +
        ((d.F i c : ℝ) - ((meanQ (d.uF i) : ℝ) - meanQ (d.wF i))) ^ 2) ≤
        2 * lossK κ ρ β * Λ ^ i * a i ∧
      d.dev i + |d.signed i| ≤ 4 * ρ * lossK κ ρ β * Λ ^ i * a (i + 1) := by
  intro i hi him
  obtain ⟨-, -, -, hl4⟩ := loss_ge hκ hβ hrel.rho hy hv hg
  have hΛ2 : 2 ≤ Λ := hl4.trans hΛ
  have hinv := inv_all hκ hβ hy hv hg hm hrel harr h1 hΛ hdom i hi him
  obtain ⟨-, -, hdev, -, hsq, -, -⟩ := pass_est hκ hβ hrel harr h1.comp hΛ2 hdom hi him hinv
  obtain ⟨hmass, hcm, hvar, hsig, -, -⟩ := hinv
  obtain ⟨-, -, hρK, -⟩ := lossK_ge hκ hβ hrel.rho
  have hΛ0 : 0 ≤ Λ ^ i := pow_nonneg (by linarith) i
  have ha1 : 0 ≤ a (i + 1) := le_trans hrel.pos.le (hrel.floor (i + 1) (by omega) (by omega))
  refine ⟨?_, hvar, hsig, ?_, ?_, ?_, ?_⟩
  · have hcmi : d.cmass i ≤ Λ ^ i * a i := by
      rcases Nat.lt_or_ge i 2 with h | h
      · obtain rfl : i = 1 := by omega
        rw [h1.comp]
        exact mul_nonneg hΛ0 (le_trans hrel.pos.le (hrel.floor 1 le_rfl (by omega)))
      · have := hrel.compLe (i - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
        exact hcm.trans (mul_le_mul_of_nonneg_left this hΛ0)
    linarith
  · intro h
    have := inv_all hκ hβ hy hv hg hm hrel harr h1 hΛ hdom (i + 1) (by omega) (by omega)
    exact this.2.2.2.2.1
  · rcases Nat.lt_or_ge i m with h | h
    · have := inv_all hκ hβ hy hv hg hm hrel harr h1 hΛ hdom (i + 1) (by omega) (by omega)
      exact this.2.2.2.2.2
    · obtain rfl : i = m := by omega
      exact permanent_le hκ hβ hy hv hg hm hrel harr h1 hΛ hdom
  · calc _ ≤ 2 * (lossK κ ρ β * Λ ^ i * a i) := hsq
      _ = 2 * lossK κ ρ β * Λ ^ i * a i := by ring
  · have hs : |d.signed i| ≤ ρ * lossK κ ρ β * Λ ^ i * a (i + 1) := by
      calc |d.signed i| ≤ Λ ^ i * a (i + 1) := hsig
        _ = 1 * (Λ ^ i * a (i + 1)) := by ring
        _ ≤ ρ * lossK κ ρ β * (Λ ^ i * a (i + 1)) :=
            mul_le_mul_of_nonneg_right hρK (mul_nonneg hΛ0 ha1)
        _ = ρ * lossK κ ρ β * Λ ^ i * a (i + 1) := by ring
    linarith

theorem coef14_le {ρ Kq : ℝ} (hρ : 1 ≤ ρ) (hK : 1 ≤ Kq) :
    2 * Kq + 2 * ρ * (2 * ρ * Kq + 1) + 2 * (2 * ρ * Kq + 1) ≤ 14 * ρ ^ 2 * Kq := by
  have h0 : 0 ≤ ρ - 1 := by linarith
  have h1 : 0 ≤ Kq - 1 := by linarith
  have h2 : 1 ≤ ρ * Kq := one_le_mul_of_one_le_of_one_le hρ hK
  have h3 : ρ * Kq ≤ ρ ^ 2 * Kq := by nlinarith
  have h4 : Kq ≤ ρ * Kq := by nlinarith
  have h5 : ρ ≤ ρ * Kq := by nlinarith
  nlinarith

/-- The arithmetic of (eq:band). -/
theorem band_arith {σ S N sv Kq ρ Λi ai ai1 : ℝ} (hσ : σ ≤ Kq * Λi * ai)
    (hS : |S| ≤ Λi * ai1) (hsv : sv ≤ (2 * ρ * Kq + 1) * Λi * ai1) (hN : 0 < N)
    (hcs : ai1 ^ 2 ≤ ρ * (N * ai)) (hanti : ai1 ≤ ai) (hρ : 1 ≤ ρ) (hK : 1 ≤ Kq) (hΛ : 1 ≤ Λi)
    (hai1 : 0 ≤ ai1) (hsv0 : 0 ≤ sv) :
    2 * σ + (2 * |S| / N + 1 + 1) * sv ≤ 14 * ρ ^ 2 * Kq * (Λi * Λi) * ai := by
  have hΛ0 : 0 ≤ Λi := by linarith
  have hai : 0 ≤ ai := hai1.trans hanti
  have hP : 0 ≤ (2 * ρ * Kq + 1) * Λi := mul_nonneg (by nlinarith) hΛ0
  have hΛΛ : Λi ≤ Λi * Λi := le_mul_of_one_le_right hΛ0 hΛ
  have t1 : 2 * σ ≤ 2 * Kq * (Λi * Λi) * ai := by
    have : Kq * Λi * ai ≤ Kq * (Λi * Λi) * ai :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛΛ (by linarith)) hai
    linarith
  have t2 : 2 * |S| / N * sv ≤ 2 * ρ * (2 * ρ * Kq + 1) * (Λi * Λi) * ai := by
    have e1 : 2 * |S| / N * sv ≤ 2 * (Λi * ai1) / N * ((2 * ρ * Kq + 1) * Λi * ai1) := by
      have h1 : 2 * |S| / N ≤ 2 * (Λi * ai1) / N := by
        apply div_le_div_of_nonneg_right _ hN.le; linarith
      have h2 : 0 ≤ 2 * (Λi * ai1) / N := by positivity
      calc 2 * |S| / N * sv ≤ 2 * (Λi * ai1) / N * sv :=
            mul_le_mul_of_nonneg_right h1 hsv0
        _ ≤ 2 * (Λi * ai1) / N * ((2 * ρ * Kq + 1) * Λi * ai1) :=
            mul_le_mul_of_nonneg_left hsv h2
    have e2 : ai1 ^ 2 / N ≤ ρ * ai := by
      rw [div_le_iff₀ hN]; linarith
    have hc : 0 ≤ 2 * (2 * ρ * Kq + 1) * (Λi * Λi) := by
      have : 0 ≤ 2 * ρ * Kq + 1 := by nlinarith
      positivity
    calc 2 * |S| / N * sv
        ≤ 2 * (Λi * ai1) / N * ((2 * ρ * Kq + 1) * Λi * ai1) := e1
      _ = 2 * (2 * ρ * Kq + 1) * (Λi * Λi) * (ai1 ^ 2 / N) := by ring
      _ ≤ 2 * (2 * ρ * Kq + 1) * (Λi * Λi) * (ρ * ai) := mul_le_mul_of_nonneg_left e2 hc
      _ = 2 * ρ * (2 * ρ * Kq + 1) * (Λi * Λi) * ai := by ring
  have t3 : 2 * sv ≤ 2 * (2 * ρ * Kq + 1) * (Λi * Λi) * ai := by
    have h' : 0 ≤ 2 * ρ * Kq + 1 := by nlinarith
    have : (2 * ρ * Kq + 1) * Λi * ai1 ≤ (2 * ρ * Kq + 1) * (Λi * Λi) * ai :=
      calc (2 * ρ * Kq + 1) * Λi * ai1 ≤ (2 * ρ * Kq + 1) * Λi * ai :=
            mul_le_mul_of_nonneg_left hanti hP
        _ ≤ (2 * ρ * Kq + 1) * (Λi * Λi) * ai :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛΛ h') hai
    linarith
  have hcoef := coef14_le hρ hK
  have hX : 0 ≤ Λi * Λi * ai := mul_nonneg (mul_nonneg hΛ0 hΛ0) hai
  calc 2 * σ + (2 * |S| / N + 1 + 1) * sv = 2 * σ + 2 * |S| / N * sv + 2 * sv := by ring
    _ ≤ (2 * Kq + 2 * ρ * (2 * ρ * Kq + 1) + 2 * (2 * ρ * Kq + 1)) * (Λi * Λi * ai) := by
        linarith
    _ ≤ 14 * ρ ^ 2 * Kq * (Λi * Λi * ai) := mul_le_mul_of_nonneg_right hcoef hX
    _ = 14 * ρ ^ 2 * Kq * (Λi * Λi) * ai := by ring

/-- **(eq:band)** at an unpaired pass: for the band of ranks `[z, 2z)` of the survivors of pass `i`
(no companion), `z · E_{i,z} ≤ 14 ρ² K Λ^{2i} a_i`, given the Cauchy–Schwarz scaling in the other
direction, `a_{i+1}² ≤ ρ N_i a_i` (both hold for the manuscript's scales, (eq:moment)). Above the
signed-mean scale the tail bound pays; below it, `z` is at most that scale and the band holds at
most all survivors. -/
theorem band_le {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hm : 1 ≤ m) (hrel : d.Relations m a aF E ρ) (harr : d.Arrivals m κ β E a)
    (h1 : d.FirstPass a E y₁ v₁ g₀) (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ)
    (hdom : d.Dominated m a aF Λ) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hunp : d.cmass i = 0)
    (hcs' : a (i + 1) ^ 2 ≤ ρ * (d.N i * a i)) {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ) * ∑ c, ((survAbove (d.A i c) (d.F i c) (z - 1) -
        survAbove (d.A i c) (d.F i c) (2 * z - 1) : ℕ) : ℝ) ≤
      14 * ρ ^ 2 * lossK κ ρ β * Λ ^ (2 * i) * a i := by
  obtain ⟨-, -, -, hl4⟩ := loss_ge hκ hβ hrel.rho hy hv hg
  have hΛ2 : 2 ≤ Λ := hl4.trans hΛ
  have hinv := inv_all hκ hβ hy hv hg hm hrel harr h1 hΛ hdom i hi him
  obtain ⟨hN, hs0, -, -, -, -, -⟩ := pass_est hκ hβ hrel harr h1.comp hΛ2 hdom hi him hinv
  obtain ⟨hmass, -, hvar, hsig, -, -⟩ := hinv
  obtain ⟨Kq, hKq⟩ : ∃ K, K = lossK κ ρ β := ⟨_, rfl⟩
  rw [← hKq] at hvar hs0 ⊢
  have hρ := hrel.rho
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨hKq1, -, hρK, -⟩ := lossK_ge hκ hβ hρ
  rw [← hKq] at hKq1 hρK
  have hΛ1 : 1 ≤ Λ ^ i := one_le_pow₀ (by linarith)
  have hΛ0 : 0 ≤ Λ ^ i := by linarith
  have hΛ2i : Λ ^ (2 * i) = Λ ^ i * Λ ^ i := by rw [two_mul, pow_add]
  have hE := hrel.pos
  have hai : E ≤ a i := hrel.floor i hi (by omega)
  have hai1 : E ≤ a (i + 1) := hrel.floor (i + 1) (by omega) (by omega)
  have hanti := hrel.anti i hi him
  have hLK := hrel.capPos i hi him
  have hL1 : (1 : ℝ) ≤ d.L i := by exact_mod_cast hLK.1
  have hK1 : (1 : ℝ) ≤ d.K i := by exact_mod_cast hLK.2
  -- the references are below the caps
  obtain ⟨hu, hw⟩ := d.mean_le_mass i
  obtain ⟨huF, hwF⟩ := d.cmean_le_cmass i
  rw [hunp, zero_div] at huF hwF
  have hcap := hdom.cap i hi him
  have hmL : d.mass i / d.N i ≤ d.L i := by
    rw [div_le_iff₀ hN]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Λ ^ i) (lt_of_lt_of_le hE hai)]
  have m1 := meanQ_nonneg (d.u i)
  have m2 := meanQ_nonneg (d.w i)
  -- the separation scale `z₀ = 2|signed|/N + 1`
  have hμA := d.abs_mean_le i hN
  have hμF := d.abs_cmean_le i
  rw [hunp, add_zero] at hμA
  rw [hunp, zero_div] at hμF
  obtain ⟨z₀, hz₀⟩ : ∃ z, z = 2 * |d.signed i| / d.N i + 1 := ⟨_, rfl⟩
  have hz₀pos : 0 < z₀ := by rw [hz₀]; positivity
  have hband := pass_band_le (d.u i) (d.w i) (d.uF i) (d.wF i) (d.L i) (d.K i)
    (μuF := meanQ (d.uF i)) (μwF := meanQ (d.wF i))
    (hu.trans hmL) (hw.trans hmL) (by linarith) (by linarith) hz₀pos
    (by rw [hz₀, mul_div_assoc]; linarith) (by linarith [abs_nonneg ((meanQ (d.uF i) : ℝ) -
      meanQ (d.wF i))]) hz
  have hσ : sqDev (d.u i) (meanQ (d.u i)) + sqDev (d.w i) (meanQ (d.w i)) +
      sqDev (d.uF i) (meanQ (d.uF i)) + sqDev (d.wF i) (meanQ (d.wF i)) = d.var i + d.cvar i := by
    unfold var cvar; ring
  have hsv : ∑ c, (survAbove (clipSigned (d.u i c) (d.w i c) (d.L i))
      (clipSigned (d.uF i c) (d.wF i c) (d.K i)) 0 : ℝ) = d.surv i 0 := rfl
  rw [hσ, hsv] at hband
  have hband' : (z : ℝ) * ∑ c, ((survAbove (d.A i c) (d.F i c) (z - 1) -
      survAbove (d.A i c) (d.F i c) (2 * z - 1) : ℕ) : ℝ) ≤
      2 * (d.var i + d.cvar i) + (z₀ + 1) * d.surv i 0 := hband
  refine hband'.trans ?_
  rw [hz₀, hΛ2i]
  exact band_arith hvar hsig hs0 hN hcs' hanti hρ hKq1 hΛ1 (le_trans hE.le hai1)
    (surv_nonneg i 0)

/-- **(eq:band) above the allowance threshold, at any pass** (paired passes included): for a band of
ranks `[z, 2z)` with `z ≥ 2` and `(z − 1) N_i ≥ 2Λ^i (a_{i+1} + aF_{i−1})` (the band starts above the
allowance threshold `2Λ^i (a_{i+1} + aF_{i−1}) / N_i`, which by the invariant is at least twice both
actual signed means; a band above the actual means but below this threshold is not covered),
`z · E_{i,z} ≤ 2K Λ^i a_i`. At a paired pass `i = j + 1` the ordinary bands start above `Z_j`, and
`Z_j ≍ D^{t_j+3c}` exceeds this threshold (`paired_band_scale`); they hold only main ranks when also
`K_j < z` (`pairing_above_cap`, `comp_cap_lt`). -/
theorem band_le_above {y₁ v₁ g₀ : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hy : 0 ≤ y₁) (hv : 0 ≤ v₁)
    (hg : 0 ≤ g₀) (hm : 1 ≤ m) (hrel : d.Relations m a aF E ρ) (harr : d.Arrivals m κ β E a)
    (h1 : d.FirstPass a E y₁ v₁ g₀) (hΛ : loss κ ρ β y₁ v₁ g₀ ≤ Λ)
    (hdom : d.Dominated m a aF Λ) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) {z : ℕ} (hz : 2 ≤ z)
    (hzsep : 2 * Λ ^ i * (a (i + 1) + aF (i - 1)) ≤ d.N i * ((z - 1 : ℕ) : ℝ)) :
    (z : ℝ) * ∑ c, ((survAbove (d.A i c) (d.F i c) (z - 1) -
        survAbove (d.A i c) (d.F i c) (2 * z - 1) : ℕ) : ℝ) ≤
      2 * lossK κ ρ β * Λ ^ i * a i := by
  obtain ⟨-, -, -, hl4⟩ := loss_ge hκ hβ hrel.rho hy hv hg
  have hΛ2 : 2 ≤ Λ := hl4.trans hΛ
  have hinv := inv_all hκ hβ hy hv hg hm hrel harr h1 hΛ hdom i hi him
  obtain ⟨-, -, -, -, -, -, htail⟩ := pass_est hκ hβ hrel harr h1.comp hΛ2 hdom hi him hinv
  have ht := htail (z - 1) (by omega) hzsep
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - 1)
  have hband : ∑ c, ((survAbove (d.A i c) (d.F i c) (z - 1) -
      survAbove (d.A i c) (d.F i c) (2 * z - 1) : ℕ) : ℝ) ≤ d.surv i (z - 1) :=
    sum_le_sum fun c _ => by exact_mod_cast Nat.sub_le _ _
  have hzz : (z : ℝ) ≤ 2 * ((z - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ z)]; push_cast
    have : (2 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hK0 : 0 ≤ lossK κ ρ β * Λ ^ i * a i := by
    have := (lossK_ge hκ hβ hrel.rho).1
    have : 0 ≤ Λ ^ i := pow_nonneg (by linarith) i
    have : 0 ≤ a i := le_trans hrel.pos.le (hrel.floor i hi (by omega))
    positivity
  have hs0 : 0 ≤ ∑ c, ((survAbove (d.A i c) (d.F i c) (z - 1) -
      survAbove (d.A i c) (d.F i c) (2 * z - 1) : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc (z : ℝ) * ∑ c, ((survAbove (d.A i c) (d.F i c) (z - 1) -
        survAbove (d.A i c) (d.F i c) (2 * z - 1) : ℕ) : ℝ)
      ≤ (2 * ((z - 1 : ℕ) : ℝ)) * (lossK κ ρ β * Λ ^ i * a i / ((z - 1 : ℕ) : ℝ)) :=
        mul_le_mul hzz (hband.trans ht) hs0 (by positivity)
    _ = 2 * lossK κ ρ β * Λ ^ i * a i := by field_simp

end Step

end Passes

end Routing

end ExplicitMajority
