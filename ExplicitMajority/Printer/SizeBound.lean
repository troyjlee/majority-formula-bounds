import ExplicitMajority.Printer.Capacity
import ExplicitMajority.Round.Assembly

/-!
# A polynomial bound on the circuit and all count tables

The bounds use the graph and round hypotheses only. They precede any
implementation of circuit generation on a machine.
-/

namespace ExplicitMajority.Global

open Filter Scale Printer

private theorem multiplier_coarse (C : ℕ) :
    ∀ᶠ n in atTop, (D (L n):ℝ) ^ (preCopy + C * ((m (L n) : ℝ) * c (L n)) + 1) *
      (T (L n):ℝ) ^ (C * m (L n) ^ 3) ≤ (B n:ℝ)^32 := by
  have hmc : Tendsto (fun l => (C : ℝ) * ((m l : ℝ) * c l)) atTop (nhds 0) := by
    simpa only [mul_zero] using mc_tendsto.const_mul (C : ℝ)
  filter_upwards [L_atTop.eventually (hmc.eventually_lt_const one_pos),
    L_atTop.eventually (loss_subpower C 3 one_pos),
    L_atTop.eventually (D_le_rpow one_pos)] with n hm ht hd
  have hpre := alpha_bounds.2
  unfold alpha at hpre
  have hu := Real.rpow_le_rpow_of_exponent_le (one_le_D (L n))
    (show preCopy + C * ((m (L n) : ℝ) * c (L n)) + 1 ≤ ((15:ℕ):ℝ) by
      push_cast; linarith [tau_pos])
  rw [Real.rpow_natCast] at hu
  rw [Real.rpow_one] at ht
  have hb : (D (L n):ℝ) ≤ (B n:ℝ)^2 := by
    rw [show (1:ℝ)+1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hd
    simpa [B] using hd
  apply (mul_le_mul hu ht (by positivity) (by positivity)).trans
  rw [← pow_succ]
  exact (pow_le_pow_left₀ (by positivity) hb 16).trans_eq (by ring)

namespace Scheme

variable (S : Scheme)

theorem storage (h : S.Valid) (hc : S.Costs) :
    ∃ C : ℕ, ∀ᶠ n in atTop,
      let K := S.construction n
      let t := (S.params n).rounds n
      (∀ s ≤ t, K.total t s ≤ n^(76+C)) ∧
        ∀ j : Fin n, (K.circuit n j).length ≤ n^(220+C) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop S.cutoff, eventually_ge_atTop 2, hC 1 one_pos le_rfl,
    Reader.reader S.graph h.spectral, Reader.price_le one_pos, B_le_log_log,
    L_atTop.eventually (D_le_rpow one_pos), multiplier_coarse C] with n hn hn2 hloc hr hp hb hd hu
  obtain ⟨κ, μ, hw, hk, hm, hi, hg, hμ⟩ := hloc
  let K := S.construction n
  let r := S.keep n (K.finalLay n) + K.baselines (K.finalLay n)
  let ρ := fun a : K.Lay => Reader.price n (S.keep n a + K.baselines a)
  have nonneg (x : ℕ) : 0 ≤ Reader.price n x := by unfold Reader.price; positivity
  have hread := hr (B n ^ 6) (by have := B_ge_two n; positivity) le_rfl
  have hkeep := h.kept n hn
  have hcost : K.CostBound κ μ ρ := {
    toCharges := hw
    readout_cost := fun a cost => densityReadout_cost hread _ _ (hkeep.geometry a).keep_le
      (nonneg _) cost
  }
  have hb0 : B n ≤ n := hb.trans ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _))
  have hb' : (S.params n).B ≤ n := (h.base n hn).le.trans hb0
  have hd' : (S.params n).d ≤ (S.params n).B ^ 4 := by
    rw [h.base n hn]
    exact d_le le_rfl hd hg
  have he := hkeep.geometry (K.finalLay n)
  have hpos : 0 < r := Nat.add_pos_right _ he.pos
  have hpop : r ≤ n^16 := by
    apply Params.population_le (by omega : 1 ≤ n) hb' hd'
    have eq : ((S.params n).B * (S.params n).d) ^ (S.params n).rounds n =
        K.baselines (K.finalLay n) := by
      rw [K.baselines_finalLay (S.sound h n hn), mul_pow, mul_comm]
    rw [eq, h.base n hn]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans he.gap
  have hprice : ρ (K.finalLay n) ≤ (n:ℝ)^140 := by
    apply (hp r hpos hpop).trans
    rw [Real.rpow_one]
    have hx : (r:ℝ) ≤ (n:ℝ)^16 := by exact_mod_cast hpop
    have hy : (B n:ℝ) ≤ n := by exact_mod_cast hb0
    calc
      _ ≤ (n:ℝ)^16*(n:ℝ)^123*n := by gcongr
      _ = _ := by ring
  rw [← h.base n hn] at hu
  exact K.space hcost hk hm hn2 hb' hd' (hμ.trans hu) hi (fun _ => nonneg _) hprice

end Scheme
end ExplicitMajority.Global
namespace ExplicitMajority.Round.Algorithm

open Global Printer Filter Polynomial

/-- A polynomial bound on every count used to choose rotations and on the
binary circuit supplied to the unfolding machine, without assuming Generates. -/
theorem storage (Y : Algorithm) (hg : Y.Graphs) (hr : Y.Sound) (hp : Y.Prices) :
    ∃ p : Polynomial ℕ, ∀ᶠ n in atTop,
      let K := (Y.design.scheme 0).construction n
      let t := (Side.params n).rounds n
      (∀ s ≤ t, ∑ i, ((K.stage t s).2 i).leaves ≤ p.eval n) ∧
      ∀ j : Fin n, (K.circuit n j).compile.length ≤ p.eval n := by
  obtain ⟨N,hN⟩ := Y.design.valid (Y.spectral hg) (Y.valid hg hr)
  obtain ⟨d,hd⟩ := (Y.design.scheme N).storage hN (Y.design.costs (Y.prices hp) N)
  let b : Polynomial ℕ := X^(220+d)
  refine ⟨X^(76+d) + (b*(C 2 * b*(X+C 1+C 5)+C 20)+C 8), ?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨hc,hk⟩ := hn
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, b]
  refine ⟨fun s hs => (hc s hs).trans (Nat.le_add_right _ _), fun j => ?_⟩
  apply (Circuit.length_compile _).trans
  apply le_trans _ (Nat.le_add_left _ _)
  have hw : Printer.width n ≤ n + 1 := Nat.add_le_add_right (Nat.log_le_self 2 n) 1
  have hl : (((Y.design.scheme 0).construction n).circuit n j).length ≤ n^(220+d) := hk j
  gcongr

end ExplicitMajority.Round.Algorithm
