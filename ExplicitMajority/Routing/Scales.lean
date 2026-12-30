import ExplicitMajority.Routing.Exponents
import ExplicitMajority.Routing.Induction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scales of the passes and the explicit loss model (§5.4)

The signed induction (`Routing/Induction.lean`) takes the scales of the passes through the
structures `Relations` (the relations between the allowances, the column counts, the caps and the
cuts, with rounding slack `ρ`) and `Dominated` (the caps and the forward cuts dominate the
accumulated loss `Λ^i`). This file derives both from the exponents of §5.4.

**`relations_of_exponents`.** Let `D > 1`, `r > 0`, and let every scale be a power of `D` up to a
factor two (the manuscript rounds to powers of two): columns `N_i ≍ r D^{x_i}`, caps
`L_i ≥ D^{l_i} Θ / 2` and `K_i ≥ D^{t_i} Θ / 2` (`Θ ≥ 1` is the cap slack, `T^{Cm²}` in the
manuscript), cuts `W_i ≥ D^{w_i}/2`, `W⁻_i ≥ D^{w⁻_i}/2`, `V_i ≥ D^{v_i}/2`; the allowances are
`a_i = 𝓔 D^{u_i}` and `aF_i = 𝓔 D^{uF_i}` with `𝓔 = r D^b`. If the exponents satisfy the linear
inequalities listed in `ExpRelations` and `ExpDominated` (the moment identity (eq:moment), the cut
and cap exponents against the allowances, and separation by at least `c` at the forward cuts), then
`Relations` holds with `ρ = 4`, and `Dominated` holds as soon as

  `Θ ≥ 8 Λ^m` and `D^c ≥ 16 Λ^m`.

This is the explicit form of the manuscript's "a cap that must dominate a mean gets an additional
factor `T^{Cm²}`" and "the forward cut … exceeds this scale by a power `D^{Ω(c)}`": the losses
accumulated over all `m` passes are bounded first (`Λ^m`), and the cap slack and `D^c` are then
required to dominate them.

**`schedule_exponents_wait`.** The exponents of §5.4 satisfy those inequalities, for every pass
`1 ≤ i ≤ m`: the recursion (eq:widths), `x_1 = 0`, `x_i = b − c − δ_i`, `l_i = 2(u_i − u_{i+1})`, the
forward cuts `w_i = u_i − u_{i+2}` at every pass, the first included, and the return cuts
`V_i ≍ D^{u_i}`; the first return cut is `D^ζ`, and the manuscript is `ζ = 1` (`V_1 ≍ D`, so that
`(W_1, V_1]` waits for pass 3, the delayed edge of §7.1; the side cut `Z` only decides which of the
permanent ranks above `V_1` go to side level one; `ζ > 1` gives variants with a longer first
waiting strip). At a split pass `j` (`e_j > 0`, `δ_{j+1} = 0` at the paired pass `j + 1`): the main
forward cut `w_j − e_j`, the companion allowance `u_{j+2} + e_j` and the companion cap
`t_j = u_{j+2} + e_j + c` at pass `j + 1`; at an unpaired pass the companion is empty, with
allowance `u_{i+2}` and cap `l_i`. At the last passes the exact equality `W_{m−1} = V_{m−1}` (the
manuscript sets them equal) is `ScalesOf.penult`, and `V_m = 0` is `ScalesOf.final`; the exponents
only give `w_{m−1} = u_{m−1}`, which with factor-two rounding would not force the cuts to coincide.
`schedule_exponents` is a variant whose first pass forwards everything below `D^ζ`; both are
specializations of `schedule_exponents_gen`.

**Further scales.** `band_rel`: the reverse Cauchy–Schwarz scaling `a_{i+1}² ≤ 4 N_i a_i` used by
(eq:band). `paired_band_scale`: at a paired pass `Z_j ≍ D^{t_j+3c}` is above twice both signed means
when `D^{3c} ≥ 16 Λ^i` (the separation hypothesis of `Passes.band_le_above`). `comp_cap_lt`: the
companion cap is below `Z_j` when it is at most `2 D^{t_j} Θ` and `4Θ < D^{3c}`; `ScalesOf` bounds the
caps only from below, so this is a separate condition, needed to say that only main ranks survive
in the bands above `Z_j` (`pairing_above_cap`).
-/

namespace ExplicitMajority

namespace Routing

open Real

/-! ### Powers of `D` -/

section Rpow

variable {D : ℝ}

theorem rpow_pos' (hD : 1 < D) (x : ℝ) : 0 < D ^ x := Real.rpow_pos_of_pos (by linarith) x

theorem rpow_mono' (hD : 1 < D) {x y : ℝ} (h : x ≤ y) : D ^ x ≤ D ^ y :=
  Real.rpow_le_rpow_of_exponent_le hD.le h

theorem rpow_add' (hD : 1 < D) (x y : ℝ) : D ^ (x + y) = D ^ x * D ^ y :=
  Real.rpow_add (by linarith) x y

theorem one_le_rpow' (hD : 1 < D) {x : ℝ} (h : 0 ≤ x) : 1 ≤ D ^ x :=
  Real.one_le_rpow hD.le h

end Rpow

/-! ### From exponents to the relations of the induction -/

/-- The linear relations between the exponents behind `Relations`. -/
structure ExpRelations (m : ℕ) (u uF xE lE tE wE wmE vE : ℕ → ℝ) (b : ℝ) : Prop where
  moment : ∀ i, 1 ≤ i → i ≤ m → xE i + b + u i ≤ 2 * (b + u (i + 1))
  nonneg : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 ≤ u i
  last : u (m + 1) = 0
  anti : ∀ i, 1 ≤ i → i ≤ m → u (i + 1) ≤ u i
  wait : ∀ i, 1 ≤ i → i + 2 ≤ m → u i ≤ wE i + u (i + 2)
  ret : ∀ i, 1 ≤ i → i < m → u i ≤ vE i
  cap : ∀ i, 1 ≤ i → i ≤ m → u i ≤ lE i
  split : ∀ i, 1 ≤ i → i < m → u i ≤ wmE i + uF i
  comp : ∀ i, 2 ≤ i → i ≤ m → uF (i - 1) ≤ tE i
  compLe : ∀ i, 1 ≤ i → i < m → uF i ≤ u (i + 1)

/-- The linear relations between the exponents behind `Dominated`: caps at least the allowance per
column, and forward cuts above the signed-mean scale by `c`. -/
structure ExpDominated (m : ℕ) (u uF xE lE tE wmE : ℕ → ℝ) (b c : ℝ) : Prop where
  cap : ∀ i, 1 ≤ i → i ≤ m → b + u i ≤ xE i + lE i
  ccap : ∀ i, 2 ≤ i → i ≤ m → b + uF (i - 1) ≤ xE i + tE i
  sep : ∀ i, 1 ≤ i → i < m → b + u (i + 1) + c ≤ xE i + wmE i
  csep : ∀ i, 1 ≤ i → i < m → b + uF (i - 1) + c ≤ xE i + wmE i

/-- The scales of the passes are powers of `D` up to a factor two. -/
structure ScalesOf (d : Passes) (m : ℕ) (D r Θ : ℝ) (xE lE tE wE wmE vE : ℕ → ℝ) : Prop where
  N_le : ∀ i, 1 ≤ i → i ≤ m → d.N i ≤ 2 * r * D ^ xE i
  N_ge : ∀ i, 1 ≤ i → i ≤ m → r * D ^ xE i / 2 ≤ d.N i
  L_ge : ∀ i, 1 ≤ i → i ≤ m → D ^ lE i * Θ / 2 ≤ d.L i
  K_ge : ∀ i, 2 ≤ i → i ≤ m → D ^ tE i * Θ / 2 ≤ d.K i
  W_ge : ∀ i, 1 ≤ i → i + 2 ≤ m → D ^ wE i / 2 ≤ d.W i
  Wm_ge : ∀ i, 1 ≤ i → i < m → D ^ wmE i / 2 ≤ d.Wm i
  V_ge : ∀ i, 1 ≤ i → i < m → D ^ vE i / 2 ≤ d.V i
  /-- The routing at the ends and the order of the cuts. -/
  cuts : ∀ i, d.Wm i ≤ d.W i ∧ d.W i ≤ d.V i
  first : d.W 0 = d.V 0
  penult : d.W (m - 1) = d.V (m - 1)
  final : d.V m = 0
  capPos : ∀ i, 1 ≤ i → i ≤ m → 1 ≤ d.L i ∧ 1 ≤ d.K i
  cutPos : ∀ i, 1 ≤ i → i < m → 1 ≤ d.Wm i

/-- A tail relation: if `S ≥ D^s/2` and `u ≤ s + u'`, then `E D^u ≤ 4 S (E D^{u'})`. -/
theorem tail_rel {D E S s u u' : ℝ} (hD : 1 < D) (hE : 0 < E) (hS : D ^ s / 2 ≤ S)
    (h : u ≤ s + u') : E * D ^ u ≤ 4 * S * (E * D ^ u') := by
  have h1 : D ^ u ≤ D ^ s * D ^ u' := by rw [← rpow_add' hD]; exact rpow_mono' hD h
  have h2 : 0 ≤ D ^ u' := (rpow_pos' hD u').le
  calc E * D ^ u ≤ E * (D ^ s * D ^ u') := mul_le_mul_of_nonneg_left h1 hE.le
    _ = 2 * (D ^ s / 2) * (E * D ^ u') := by ring
    _ ≤ 2 * S * (E * D ^ u') := by gcongr
    _ ≤ 4 * S * (E * D ^ u') := by
        have : 0 ≤ S * (E * D ^ u') := mul_nonneg ((by positivity : (0 : ℝ) ≤ D ^ s / 2).trans hS)
          (mul_nonneg hE.le h2)
        linarith

/-- **The relations from the exponents** (with `ρ = 4`), and **the domination of the loss** when
`Θ ≥ 8 Λ^m` and `D^c ≥ 16 Λ^m`. -/
theorem relations_of_exponents {d : Passes} {m : ℕ} {D r b c Θ Λ : ℝ}
    {u uF xE lE tE wE wmE vE : ℕ → ℝ} (hD : 1 < D) (hr : 0 < r) (hΘ1 : 1 ≤ Θ) (hΛ : 1 ≤ Λ)
    (hsc : ScalesOf d m D r Θ xE lE tE wE wmE vE) (hexp : ExpRelations m u uF xE lE tE wE wmE vE b)
    (hdomE : ExpDominated m u uF xE lE tE wmE b c) (hΘ : 8 * Λ ^ m ≤ Θ)
    (hDc : 16 * Λ ^ m ≤ D ^ c) :
    d.Relations m (fun i => r * D ^ b * D ^ u i) (fun i => r * D ^ b * D ^ uF i) (r * D ^ b) 4 ∧
      d.Dominated m (fun i => r * D ^ b * D ^ u i) (fun i => r * D ^ b * D ^ uF i) Λ := by
  have hE : 0 < r * D ^ b := mul_pos hr (rpow_pos' hD b)
  have hpow : ∀ x : ℝ, 0 < D ^ x := rpow_pos' hD
  have hΛi : ∀ i, i ≤ m → Λ ^ i ≤ Λ ^ m := fun i hi => pow_le_pow_right₀ hΛ hi
  refine ⟨⟨hE, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsc.cuts, hsc.first,
    hsc.penult, hsc.final, hsc.capPos, hsc.cutPos⟩, ⟨?_, ?_, ?_⟩⟩
  · -- floor
    intro i hi him
    have := one_le_rpow' hD (hexp.nonneg i hi him)
    calc r * D ^ b = r * D ^ b * 1 := (mul_one _).symm
      _ ≤ r * D ^ b * D ^ u i := mul_le_mul_of_nonneg_left this hE.le
  · -- last
    show r * D ^ b * D ^ u (m + 1) = r * D ^ b
    rw [hexp.last, Real.rpow_zero, mul_one]
  · -- anti
    intro i hi him
    exact mul_le_mul_of_nonneg_left (rpow_mono' hD (hexp.anti i hi him)) hE.le
  · -- Cauchy–Schwarz scaling
    intro i hi him
    show d.N i * (r * D ^ b * D ^ u i) ≤ 4 * (r * D ^ b * D ^ u (i + 1)) ^ 2
    have hN := hsc.N_le i hi him
    have hm := hexp.moment i hi him
    have h1 : D ^ xE i * D ^ b * D ^ u i ≤ (D ^ b * D ^ u (i + 1)) ^ 2 := by
      rw [← rpow_add' hD, ← rpow_add' hD, ← rpow_add' hD, sq, ← rpow_add' hD]
      exact rpow_mono' hD (by linarith)
    calc d.N i * (r * D ^ b * D ^ u i) ≤ (2 * r * D ^ xE i) * (r * D ^ b * D ^ u i) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg hE.le (hpow _).le)
      _ = 2 * r ^ 2 * (D ^ xE i * D ^ b * D ^ u i) := by ring
      _ ≤ 2 * r ^ 2 * (D ^ b * D ^ u (i + 1)) ^ 2 := by gcongr
      _ ≤ 4 * (r * D ^ b * D ^ u (i + 1)) ^ 2 := by
          have : 0 ≤ r ^ 2 * (D ^ b * D ^ u (i + 1)) ^ 2 := by positivity
          nlinarith
  · -- the waiting strip
    intro i hi him
    exact tail_rel hD hE (hsc.W_ge i hi him) (hexp.wait i hi him)
  · -- the signed permanent ranks
    intro i hi him
    have h := tail_rel hD hE (hsc.V_ge i hi him) (u := u i) (u' := 0) (by linarith [hexp.ret i hi him])
    simpa using h
  · -- the excess at the common cap
    intro i hi him
    have hL : D ^ lE i / 2 ≤ d.L i := by
      have := hsc.L_ge i hi him
      have : D ^ lE i / 2 ≤ D ^ lE i * Θ / 2 := by
        have := hpow (lE i); nlinarith
      linarith
    have h := tail_rel hD hE hL (u := u i) (u' := 0) (by linarith [hexp.cap i hi him])
    simpa using h
  · -- the companion's marks
    intro i hi him
    show r * D ^ b * D ^ u i ≤ 4 * d.Wm i * (r * D ^ b * D ^ uF i)
    exact tail_rel hD hE (hsc.Wm_ge i hi him) (hexp.split i hi him)
  · -- the excess at the companion cap
    intro i hi him
    show r * D ^ b * D ^ uF (i - 1) ≤ 4 * d.K i * (r * D ^ b)
    have hK : D ^ tE i / 2 ≤ d.K i := by
      have := hsc.K_ge i hi him
      have : D ^ tE i / 2 ≤ D ^ tE i * Θ / 2 := by
        have := hpow (tE i); nlinarith
      linarith
    have h := tail_rel hD hE hK (u := uF (i - 1)) (u' := 0) (by linarith [hexp.comp i hi him])
    simpa using h
  · -- the companion allowance is at most the next allowance
    intro i hi him
    exact mul_le_mul_of_nonneg_left (rpow_mono' hD (hexp.compLe i hi him)) hE.le
  · -- nonnegative companion allowances
    intro i
    exact (mul_pos hE (hpow _)).le
  · -- the caps dominate
    intro i hi him
    show 2 * Λ ^ i * (r * D ^ b * D ^ u i) ≤ d.N i * d.L i
    have hN := hsc.N_ge i hi him
    have hL := hsc.L_ge i hi him
    have hx : D ^ b * D ^ u i ≤ D ^ xE i * D ^ lE i := by
      rw [← rpow_add' hD, ← rpow_add' hD]; exact rpow_mono' hD (hdomE.cap i hi him)
    have hΘi : 8 * Λ ^ i ≤ Θ := (mul_le_mul_of_nonneg_left (hΛi i him) (by norm_num)).trans hΘ
    have hΛ0 : 0 ≤ Λ ^ i := pow_nonneg (by linarith) i
    calc 2 * Λ ^ i * (r * D ^ b * D ^ u i) = 2 * Λ ^ i * r * (D ^ b * D ^ u i) := by ring
      _ ≤ 2 * Λ ^ i * r * (D ^ xE i * D ^ lE i) := by gcongr
      _ ≤ (r * D ^ xE i / 2) * (D ^ lE i * Θ / 2) := by
          have : 0 ≤ r * (D ^ xE i * D ^ lE i) := by positivity
          nlinarith
      _ ≤ d.N i * d.L i := by
          gcongr
          · exact (by positivity : (0 : ℝ) ≤ r * D ^ xE i / 2).trans hN
  · -- the companion caps dominate
    intro i hi him
    show 2 * Λ ^ i * (r * D ^ b * D ^ uF (i - 1)) ≤ d.N i * d.K i
    have hN := hsc.N_ge i (by omega) him
    have hK := hsc.K_ge i hi him
    have hx : D ^ b * D ^ uF (i - 1) ≤ D ^ xE i * D ^ tE i := by
      rw [← rpow_add' hD, ← rpow_add' hD]; exact rpow_mono' hD (hdomE.ccap i hi him)
    have hΘi : 8 * Λ ^ i ≤ Θ := (mul_le_mul_of_nonneg_left (hΛi i him) (by norm_num)).trans hΘ
    have hΛ0 : 0 ≤ Λ ^ i := pow_nonneg (by linarith) i
    calc 2 * Λ ^ i * (r * D ^ b * D ^ uF (i - 1)) = 2 * Λ ^ i * r * (D ^ b * D ^ uF (i - 1)) := by
          ring
      _ ≤ 2 * Λ ^ i * r * (D ^ xE i * D ^ tE i) := by gcongr
      _ ≤ (r * D ^ xE i / 2) * (D ^ tE i * Θ / 2) := by
          have : 0 ≤ r * (D ^ xE i * D ^ tE i) := by positivity
          nlinarith
      _ ≤ d.N i * d.K i := by
          gcongr
          · exact (by positivity : (0 : ℝ) ≤ r * D ^ xE i / 2).trans hN
  · -- the forward cuts dominate
    intro i hi him
    show 2 * Λ ^ i * (r * D ^ b * D ^ u (i + 1) + r * D ^ b * D ^ uF (i - 1)) ≤ d.N i * d.Wm i
    have hN := hsc.N_ge i hi him.le
    have hW := hsc.Wm_ge i hi him
    have h1 : D ^ b * D ^ u (i + 1) * D ^ c ≤ D ^ xE i * D ^ wmE i := by
      rw [← rpow_add' hD, ← rpow_add' hD, ← rpow_add' hD]
      exact rpow_mono' hD (hdomE.sep i hi him)
    have h2 : D ^ b * D ^ uF (i - 1) * D ^ c ≤ D ^ xE i * D ^ wmE i := by
      rw [← rpow_add' hD, ← rpow_add' hD, ← rpow_add' hD]
      exact rpow_mono' hD (hdomE.csep i hi him)
    have hci : 16 * Λ ^ i ≤ D ^ c :=
      (mul_le_mul_of_nonneg_left (hΛi i him.le) (by norm_num)).trans hDc
    have hΛ0 : 0 ≤ Λ ^ i := pow_nonneg (by linarith) i
    have hp1 : 0 ≤ D ^ b * D ^ u (i + 1) := by positivity
    have hp2 : 0 ≤ D ^ b * D ^ uF (i - 1) := by positivity
    have e1 : 16 * Λ ^ i * (D ^ b * D ^ u (i + 1)) ≤ D ^ xE i * D ^ wmE i :=
      (mul_le_mul_of_nonneg_right hci hp1).trans (by linarith [h1])
    have e2 : 16 * Λ ^ i * (D ^ b * D ^ uF (i - 1)) ≤ D ^ xE i * D ^ wmE i :=
      (mul_le_mul_of_nonneg_right hci hp2).trans (by linarith [h2])
    calc 2 * Λ ^ i * (r * D ^ b * D ^ u (i + 1) + r * D ^ b * D ^ uF (i - 1))
        = r / 8 * (16 * Λ ^ i * (D ^ b * D ^ u (i + 1)) +
            16 * Λ ^ i * (D ^ b * D ^ uF (i - 1))) := by ring
      _ ≤ r / 8 * (D ^ xE i * D ^ wmE i + D ^ xE i * D ^ wmE i) := by gcongr
      _ = (r * D ^ xE i / 2) * (D ^ wmE i / 2) := by ring
      _ ≤ d.N i * d.Wm i := by
          gcongr
          · exact (by positivity : (0 : ℝ) ≤ r * D ^ xE i / 2).trans hN

/-- **The reverse Cauchy–Schwarz scaling** used by (eq:band) (`Passes.band_le`): if
`N ≥ r D^x / 2` and `2(b + u') ≤ x + b + u` (the other half of (eq:moment)), then
`(r D^b D^{u'})² ≤ 4 (N · r D^b D^u)`. -/
theorem band_rel {D r b x u u' N : ℝ} (hD : 1 < D) (hr : 0 < r) (hN : r * D ^ x / 2 ≤ N)
    (h : 2 * (b + u') ≤ x + b + u) : (r * D ^ b * D ^ u') ^ 2 ≤ 4 * (N * (r * D ^ b * D ^ u)) := by
  have h1 : (D ^ b * D ^ u') ^ 2 ≤ D ^ x * (D ^ b * D ^ u) := by
    rw [← rpow_add' hD, ← rpow_add' hD, ← rpow_add' hD, sq, ← rpow_add' hD]
    exact rpow_mono' hD (by linarith)
  have hp : 0 ≤ r * (D ^ b * D ^ u) := mul_nonneg hr.le (mul_nonneg (rpow_pos' hD b).le
    (rpow_pos' hD u).le)
  calc (r * D ^ b * D ^ u') ^ 2 = r ^ 2 * (D ^ b * D ^ u') ^ 2 := by ring
    _ ≤ r ^ 2 * (D ^ x * (D ^ b * D ^ u)) := by gcongr
    _ = 2 * (r * D ^ x / 2) * (r * (D ^ b * D ^ u)) := by ring
    _ ≤ 2 * N * (r * (D ^ b * D ^ u)) := by gcongr
    _ ≤ 4 * (N * (r * D ^ b * D ^ u)) := by
        have : 0 ≤ N * (r * (D ^ b * D ^ u)) :=
          mul_nonneg ((by positivity : (0 : ℝ) ≤ r * D ^ x / 2).trans hN) hp
        nlinarith

/-- **The start of the ordinary bands at a paired pass** (§5.4, §7.3): `Z_j ≍ D^{t_j+3c}` is above
twice both signed means when `D^{3c} ≥ 16Λ`: if `N ≥ r D^x/2`, `Z ≥ D^{t+3c}/2`, and the
allowances `𝓔D^{u₁}` (signed mean of the main comparison) and `𝓔D^{uF}` (the companion's) satisfy
`b + u₁ ≤ x + t`, `b + uF ≤ x + t`, then `2Λ(𝓔D^{u₁} + 𝓔D^{uF}) ≤ N Z` (`𝓔 = r D^b`). This is the
separation hypothesis of `Passes.band_le_above` at `z − 1 = Z`. -/
theorem paired_band_scale {D r b x t u₁ uF c Λ N Z : ℝ} (hD : 1 < D) (hr : 0 < r)
    (hN : r * D ^ x / 2 ≤ N) (hZ : D ^ (t + 3 * c) / 2 ≤ Z) (h1 : b + u₁ ≤ x + t)
    (h2 : b + uF ≤ x + t) (hc : 16 * Λ ≤ D ^ (3 * c)) :
    2 * Λ * (r * D ^ b * D ^ u₁ + r * D ^ b * D ^ uF) ≤ N * Z := by
  have hp : ∀ y : ℝ, 0 < D ^ y := rpow_pos' hD
  have e1 : D ^ b * D ^ u₁ * D ^ (3 * c) ≤ D ^ x * D ^ (t + 3 * c) := by
    rw [← rpow_add' hD, ← rpow_add' hD, ← rpow_add' hD]
    exact rpow_mono' hD (by linarith)
  have e2 : D ^ b * D ^ uF * D ^ (3 * c) ≤ D ^ x * D ^ (t + 3 * c) := by
    rw [← rpow_add' hD, ← rpow_add' hD, ← rpow_add' hD]
    exact rpow_mono' hD (by linarith)
  have f1 : 16 * Λ * (D ^ b * D ^ u₁) ≤ D ^ x * D ^ (t + 3 * c) :=
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (hp b).le (hp u₁).le)).trans (by linarith)
  have f2 : 16 * Λ * (D ^ b * D ^ uF) ≤ D ^ x * D ^ (t + 3 * c) :=
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (hp b).le (hp uF).le)).trans (by linarith)
  calc 2 * Λ * (r * D ^ b * D ^ u₁ + r * D ^ b * D ^ uF)
      = r / 8 * (16 * Λ * (D ^ b * D ^ u₁) + 16 * Λ * (D ^ b * D ^ uF)) := by ring
    _ ≤ r / 8 * (D ^ x * D ^ (t + 3 * c) + D ^ x * D ^ (t + 3 * c)) := by gcongr
    _ = (r * D ^ x / 2) * (D ^ (t + 3 * c) / 2) := by ring
    _ ≤ N * Z := by
        gcongr
        exact (by positivity : (0 : ℝ) ≤ r * D ^ x / 2).trans hN

/-- **The companion cap is below `Z_j`** (§7.1, "the companion stops at its cap `K_j < Z_j`"): a
physical condition that `ScalesOf` (lower bounds only) does not impose. If `K ≤ 2 D^t Θ`,
`4Θ < D^{3c}` and `Z ≥ D^{t+3c}/2`, then `K < Z`. -/
theorem comp_cap_lt {D t c Θ K Z : ℝ} (hD : 1 < D) (hK : K ≤ 2 * D ^ t * Θ)
    (hΘ : 4 * Θ < D ^ (3 * c)) (hZ : D ^ (t + 3 * c) / 2 ≤ Z) : K < Z := by
  have hp := rpow_pos' hD t
  have : 2 * D ^ t * Θ < D ^ (t + 3 * c) / 2 := by
    rw [rpow_add' hD]
    nlinarith
  linarith

/-! ### The exponents of §5.4 satisfy the inequalities -/

/-- **The exponent argument common to both schedules** (§5.4): the exponents of §5.4 with a first
forward cut `ω ≥ u_1 − u_3` (the manuscript's is `ω = w_1 = u_1 − u_3`), a first return cut `ζ ≥ 1`,
and the forward cuts `w_i = u_i − u_{i+2}` at the other passes satisfy `ExpRelations` and
`ExpDominated`; see `schedule_exponents_wait` for the setting. -/
theorem schedule_exponents_gen {m : ℕ} {u δ xE lE tE wE wmE vE uF : ℕ → ℝ} {v c ζ ω : ℝ}
    (split : ℕ → Prop) [DecidablePred split] (hu1 : u 1 = 1) (hu2 : u 2 = v)
    (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c) (hlast : u (m + 1) = 0)
    (hδ : ∀ i, 0 ≤ δ i) (hc : 0 ≤ c) (hv : v ≤ 1 / 2) (hζ : 1 ≤ ζ)
    (hω : 2 ≤ m → u 1 - u 3 ≤ ω)
    (hsplit : ∀ j, split j → 1 ≤ j ∧ j + 3 ≤ m ∧ δ (j + 1) = 0 ∧
      0 < max (u (j + 2) - u (j + 3) - 16 * c) 0 ∧ ¬ split (j + 1))
    (hxE : ∀ i, xE i = if i = 1 then 0 else (1 - 2 * v) - c - δ i)
    (hlE : ∀ i, lE i = 2 * (u i - u (i + 1)))
    (hwE : ∀ i, wE i = if i = 1 then ω else u i - u (i + 2))
    (hvE : ∀ i, vE i = if i = 1 then ζ else u i)
    (hwmE : ∀ i, wmE i = if split i then (u i - u (i + 2)) - max (u (i + 2) - u (i + 3) - 16 * c) 0
      else wE i)
    (huF : ∀ i, uF i = if split i then u (i + 2) + max (u (i + 2) - u (i + 3) - 16 * c) 0
      else u (i + 2))
    (htE : ∀ i, tE i = if split (i - 1) then
      u (i + 1) + max (u (i - 1 + 2) - u (i - 1 + 3) - 16 * c) 0 + c else lE i) :
    ExpRelations m u uF xE lE tE wE wmE vE (1 - 2 * v) ∧
      ExpDominated m u uF xE lE tE wmE (1 - 2 * v) c := by
  have hnn : ∀ i, 2 ≤ i → i ≤ m + 1 → 0 ≤ u i := widths_nonneg hrec hlast hδ hc
  have hgap : ∀ i, 2 ≤ i → i ≤ m → c ≤ u i - u (i + 1) := widths_gap hrec hlast hδ hc
  have hnn' : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 ≤ u i := fun i hi him => by
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl : i = 1 := by omega
      rw [hu1]; norm_num
    · exact hnn i h him
  have hanti : ∀ i, 1 ≤ i → i ≤ m → u (i + 1) ≤ u i := fun i hi him => by
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl : i = 1 := by omega
      rw [hu1, hu2]; linarith
    · linarith [hgap i h him]
  have hsm : ∀ j, split j → 17 * c ≤ ((u j - u (j + 2)) - max (u (j + 2) - u (j + 3) - 16 * c) 0) -
      (u j - u (j + 1)) ∧ u (j + 2) + max (u (j + 2) - u (j + 3) - 16 * c) 0 + 17 * c ≤ u (j + 1) := by
    intro j hj
    obtain ⟨h1, h2, -, h4, -⟩ := hsplit j hj
    exact split_main_gap hrec hlast hδ hc h1 (by omega) h4
  have hsg : ∀ j, split j → 16 * c ≤ (u (j + 1) - u (j + 3)) -
      (u (j + 2) + max (u (j + 2) - u (j + 3) - 16 * c) 0 + c) := by
    intro j hj
    obtain ⟨h1, h2, -, h4, -⟩ := hsplit j hj
    exact split_gap hrec hδ h1 (by omega) h4
  have hmom : ∀ i, 1 ≤ i → i ≤ m → xE i + (1 - 2 * v) + u i = 2 * ((1 - 2 * v) + u (i + 1)) := by
    intro i hi him
    rw [hxE]
    split_ifs with h
    · subst h; rw [hu1, hu2]; ring
    · have := hrec i (by omega) him; linarith
  -- the forward cut against the next allowance, for every unsplit pass `1 ≤ i < m`
  have hfw : ∀ i, 1 ≤ i → i < m → (1 - 2 * v) + u (i + 1) + c ≤ xE i + (u i - u (i + 2)) := by
    intro i hi him
    have h1 := hmom i hi him.le
    have h2 := hgap (i + 1) (by omega) (by omega)
    linarith
  -- the forward cuts: `w_i = u_i − u_{i+2}`, except a possibly longer first cut `ω`
  have hwE_ge : ∀ i, 1 ≤ i → i < m → u i - u (i + 2) ≤ wE i := by
    intro i hi him
    rw [hwE]
    split_ifs with h
    · subst h; exact hω (by omega)
    · exact le_rfl
  have hwE_eq : ∀ i, i ≠ 1 → wE i = u i - u (i + 2) := fun i h => by rw [hwE, ite_eq_right h]
  refine ⟨⟨fun i hi him => (hmom i hi him).le, hnn', hlast, hanti, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · -- wait
    intro i hi him
    have := hwE_ge i hi (by omega)
    linarith
  · -- ret
    intro i hi him
    rw [hvE]
    split_ifs with h
    · subst h; rw [hu1]; exact hζ
    · exact le_rfl
  · -- cap
    intro i hi him
    rw [hlE]
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl : i = 1 := by omega
      rw [hu1, hu2]; linarith
    · linarith [hrec i h him, hδ i]
  · -- split: the companion's marks
    intro i hi him
    rw [hwmE, huF]
    split_ifs with h
    · linarith
    · have := hwE_ge i hi him
      linarith
  · -- comp: the companion cap against its allowance
    intro i hi him
    rw [htE, huF]
    have e : i - 1 + 2 = i + 1 := by omega
    split_ifs with h
    · rw [e]; linarith
    · rw [e, hlE]
      have := hnn' (i + 1) (by omega) (by omega)
      linarith [hrec i (by omega) him, hδ i]
  · -- compLe
    intro i hi him
    rw [huF]
    split_ifs with h
    · linarith [(hsm i h).2]
    · exact hanti (i + 1) (by omega) (by omega)
  · -- the caps dominate
    intro i hi him
    rw [hlE]
    have := hmom i hi him
    linarith
  · -- the companion caps dominate
    intro i hi him
    rw [htE, huF]
    have e : i - 1 + 2 = i + 1 := by omega
    split_ifs with h
    · obtain ⟨-, -, hδ0, -, -⟩ := hsplit (i - 1) h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hδ0
      rw [hxE, ite_eq_right (by omega), hδ0, e]
      linarith
    · rw [e, hlE]
      have := hmom i (by omega) him
      have := hanti i (by omega) him
      linarith
  · -- the main forward cuts dominate the signed mean
    intro i hi him
    by_cases hs : split i
    · rw [hwmE, ite_eq_left hs]
      have := (hsm i hs).1
      have := hmom i hi him.le
      linarith
    · rw [hwmE, ite_eq_right hs]
      have := hwE_ge i hi him
      have := hfw i hi him
      linarith
  · -- the forward cuts dominate the companion's signed mean
    intro i hi him
    have e : i - 1 + 2 = i + 1 := by omega
    by_cases hs : split i
    · have hn : ¬ split (i - 1) := by
        intro hp
        obtain ⟨-, -, -, -, hn⟩ := hsplit (i - 1) hp
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hn
        exact hn hs
      rw [hwmE, ite_eq_left hs, huF, ite_eq_right hn, e]
      have := (hsm i hs).1
      have := hmom i hi him.le
      linarith
    · by_cases hp : split (i - 1)
      · -- pass `i` is paired: the split-pass gap
        obtain ⟨h1, h2, hδ0, -, -⟩ := hsplit (i - 1) hp
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hδ0
        have hg := hsg (i - 1) hp
        have e1 : i - 1 + 1 = i := by omega
        have e3 : i - 1 + 3 = i + 2 := by omega
        rw [e1, e, e3] at hg
        rw [hwmE, ite_eq_right hs, huF, ite_eq_left hp, hwE_eq i (by omega), hxE,
          ite_eq_right (by omega), hδ0, e, e3]
        linarith
      · rw [hwmE, ite_eq_right hs, huF, ite_eq_right hp, e]
        have := hwE_ge i hi him
        have := hfw i hi him
        linarith


/-- **A variant of the schedule** whose first pass forwards everything up to a cut `Z ≍ D^ζ`,
`ζ ≥ 1` (`W_1 = V_1 = D^ζ`, so nothing waits from pass 1, and `W⁻_1 = W_1` unless pass 1 is split):
its exponents also satisfy `ExpRelations` and `ExpDominated`. This is not the manuscript's first
pass, which keeps the forward cut `w_1 = 1 − u_3` and the return cut `V_1 ≍ D^{u_1} = D`
(`schedule_exponents_wait` with `ζ = 1`). Otherwise as there; the hypothesis `c ≤ v` is not
needed. -/
theorem schedule_exponents {m : ℕ} {u δ xE lE tE wE wmE vE uF : ℕ → ℝ} {v c ζ : ℝ}
    (split : ℕ → Prop) [DecidablePred split] (hu1 : u 1 = 1) (hu2 : u 2 = v)
    (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c) (hlast : u (m + 1) = 0)
    (hδ : ∀ i, 0 ≤ δ i) (hc : 0 ≤ c) (_hcv : c ≤ v) (hv : v ≤ 1 / 2) (hζ : 1 ≤ ζ)
    (hsplit : ∀ j, split j → 1 ≤ j ∧ j + 3 ≤ m ∧ δ (j + 1) = 0 ∧
      0 < max (u (j + 2) - u (j + 3) - 16 * c) 0 ∧ ¬ split (j + 1))
    (hxE : ∀ i, xE i = if i = 1 then 0 else (1 - 2 * v) - c - δ i)
    (hlE : ∀ i, lE i = 2 * (u i - u (i + 1)))
    (hwE : ∀ i, wE i = if i = 1 then ζ else u i - u (i + 2))
    (hvE : ∀ i, vE i = if i = 1 then ζ else u i)
    (hwmE : ∀ i, wmE i = if split i then (u i - u (i + 2)) - max (u (i + 2) - u (i + 3) - 16 * c) 0
      else wE i)
    (huF : ∀ i, uF i = if split i then u (i + 2) + max (u (i + 2) - u (i + 3) - 16 * c) 0
      else u (i + 2))
    (htE : ∀ i, tE i = if split (i - 1) then
      u (i + 1) + max (u (i - 1 + 2) - u (i - 1 + 3) - 16 * c) 0 + c else lE i) :
    ExpRelations m u uF xE lE tE wE wmE vE (1 - 2 * v) ∧
      ExpDominated m u uF xE lE tE wmE (1 - 2 * v) c := by
  have hω : 2 ≤ m → u 1 - u 3 ≤ ζ := fun hm => by
    have := widths_nonneg hrec hlast hδ hc 3 (by omega) (by omega)
    rw [hu1]; linarith
  exact schedule_exponents_gen split hu1 hu2 hrec hlast hδ hc hv hζ hω hsplit hxE hlE hwE hvE hwmE
    huF htE

/-- **The schedule's exponents** (§5.4, §7.1) satisfy the inequalities of `ExpRelations` and
`ExpDominated`, with `ζ = 1` for the manuscript: `b = 1 − 2v`, `u_1 = 1`, `u_2 = v`, the recursion
(eq:widths) and `u_{m+1} = 0` (`widths_last`); `x_1 = 0`, `x_i = b − c − δ_i`; the cap exponents
`l_i = 2(u_i − u_{i+1})`; the forward cuts `w_i = u_i − u_{i+2}` **for every pass, the first
included**; the return cuts `V_i ≍ D^{u_i}`, the first one `D^ζ` (the manuscript's `V_1 ≍ D^{u_1} = D`
is `ζ = 1`, so that `(W_1, V_1]` waits for pass 3, the delayed edge of §7.1; the side cut `Z` only
decides which of the permanent ranks above `V_1` go to side level one; `ζ > 1` gives variants with
a longer first waiting strip); at a split pass `j` (`e_j = (u_{j+2} − u_{j+3} − 16c)^+ > 0`,
`j + 3 ≤ m`, `δ_{j+1} = 0`, pass `j + 1` not split) the main forward cut `w_j − e_j`, the companion
allowance `u_{j+2} + e_j` and the companion cap `t_j = u_{j+2} + e_j + c` at pass `j + 1`; at an
unpaired pass the companion is empty, its allowance `u_{i+2}` and its cap `l_i`. -/
theorem schedule_exponents_wait {m : ℕ} {u δ xE lE tE wE wmE vE uF : ℕ → ℝ} {v c ζ : ℝ}
    (split : ℕ → Prop) [DecidablePred split] (hu1 : u 1 = 1) (hu2 : u 2 = v)
    (hrec : ∀ i, 2 ≤ i → i ≤ m → 2 * u (i + 1) = u i - δ i - c) (hlast : u (m + 1) = 0)
    (hδ : ∀ i, 0 ≤ δ i) (hc : 0 ≤ c) (hv : v ≤ 1 / 2) (hζ : 1 ≤ ζ)
    (hsplit : ∀ j, split j → 1 ≤ j ∧ j + 3 ≤ m ∧ δ (j + 1) = 0 ∧
      0 < max (u (j + 2) - u (j + 3) - 16 * c) 0 ∧ ¬ split (j + 1))
    (hxE : ∀ i, xE i = if i = 1 then 0 else (1 - 2 * v) - c - δ i)
    (hlE : ∀ i, lE i = 2 * (u i - u (i + 1)))
    (hwE : ∀ i, wE i = u i - u (i + 2))
    (hvE : ∀ i, vE i = if i = 1 then ζ else u i)
    (hwmE : ∀ i, wmE i = if split i then (u i - u (i + 2)) - max (u (i + 2) - u (i + 3) - 16 * c) 0
      else wE i)
    (huF : ∀ i, uF i = if split i then u (i + 2) + max (u (i + 2) - u (i + 3) - 16 * c) 0
      else u (i + 2))
    (htE : ∀ i, tE i = if split (i - 1) then
      u (i + 1) + max (u (i - 1 + 2) - u (i - 1 + 3) - 16 * c) 0 + c else lE i) :
    ExpRelations m u uF xE lE tE wE wmE vE (1 - 2 * v) ∧
      ExpDominated m u uF xE lE tE wmE (1 - 2 * v) c := by
  have hwE' : ∀ i, wE i = if i = 1 then u 1 - u 3 else u i - u (i + 2) := fun i => by
    rw [hwE]
    split_ifs with h
    · subst h; rfl
    · rfl
  exact schedule_exponents_gen (ω := u 1 - u 3) split hu1 hu2 hrec hlast hδ hc hv hζ
    (fun _ => le_rfl) hsplit hxE hlE hwE' hvE hwmE huF htE

end Routing

end ExplicitMajority
