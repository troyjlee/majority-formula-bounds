import ExplicitMajority.Global.Signed
import ExplicitMajority.Global.Padding

/-!
# The conditional global theorem

Manuscript, §5.7 "Proof of Theorem 1", with the one-round lemma (Lemma 10), the initialization
(Lemma 11) and the readout as explicit hypotheses (plan, "Global proof and release criteria",
item 1).

A `Construction` supplies the layouts, the initial wiring on the `2 C₀` padded slots, one round,
and a readout. A layout has wires `Fin size`, a sign for each wire, a number of baselines `r`,
and a budget predicate `Budget` on evaluated states. The round's layout and wiring may depend on
the layout and on the incoming leaf counts (which lets a construction pick cheap rotations from
formula sizes), but not on the input: one wiring must work for every state satisfying the
budgets.

* `Construction.Sound` is what the lemmas provide about states.
  - Initialization: on every word of weight `C₀` or `C₀ - 1` the initial state satisfies the
    budgets and has signed difference `weight - C₀`; the initial layout has `B^t` baselines.
  - One round: if the budgets hold and `|σ| ≤ r`, the new state satisfies the budgets, the signed
    difference is multiplied by `B d`, and the baselines by `d`.
  - Readout: under the budgets it accepts `σ = 0` and rejects `σ = -r`.
* `Construction.CostBound κ₀ μ ρ` is the cost part: initialization costs at most `κ₀ C₀`; a round
  charges at most `B d · μ` times the incoming total (the pre-copy multiplier `μ` times the `B d`
  copies, charged once); the readout has weighted multiplier `ρ ℓ`.

`build` pads the input to the two critical layers, runs `t_* = rounds n` rounds, reads out and
substitutes the padding. Every stage's wiring is shared by all thresholds; only the padding
depends on `j`.

The proof follows the paper. After `s` rounds the signed difference is `(B d)^s (weight - C₀)`
and there are `d^s B^t` baselines (`stage_sound`, `baselines_stage`). On the lower layer
`|σ_s| = (B d)^s ≤ d^s B^t`, so the round lemma applies for `s < t`, and at `s = t` the signed
difference is `0` or `-r`. The readout then separates the two critical layers, monotonicity
extends this to all words (`eval_eq_decide_of_critical`), and the padding gives the threshold
(`correct`). The costs multiply along the stages (`leaves_build_le`).
-/

namespace ExplicitMajority.Global

open Formula

/-- Parameters of the global argument: the per-round amplification `B`, the growth `d` of the
number of baselines per round, and the height `P₀` of the central columns. -/
structure Params where
  /-- Per-round amplification of the signed difference. -/
  B : ℕ
  /-- Growth of the number of baselines per round. -/
  d : ℕ
  /-- Height of the central columns. -/
  P₀ : ℕ
  two_le_B : 2 ≤ B
  one_le_d : 1 ≤ d
  one_le_P₀ : 1 ≤ P₀

namespace Params

variable (P : Params)

/-- `C₀ = P₀ B^t`: the slots per side of the padded input when `t` rounds follow. -/
def cap (t : ℕ) : ℕ := P.P₀ * P.B ^ t

theorem one_le_cap (t : ℕ) : 1 ≤ P.cap t :=
  Nat.mul_pos (by have := P.one_le_P₀; omega) (Nat.pow_pos (by have := P.two_le_B; omega))

theorem exists_le_cap (n : ℕ) : ∃ t, n ≤ P.cap t := by
  refine ⟨n, ?_⟩
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ P.B ^ n := Nat.pow_le_pow_left P.two_le_B n
  have h3 : P.B ^ n ≤ P.P₀ * P.B ^ n :=
    Nat.le_mul_of_pos_left _ (by have := P.one_le_P₀; omega)
  unfold cap
  omega

/-- `t_*`: the least number of rounds with `n ≤ P₀ B^t`. -/
def rounds (n : ℕ) : ℕ := Nat.find (P.exists_le_cap n)

theorem le_cap_rounds (n : ℕ) : n ≤ P.cap (P.rounds n) :=
  Nat.find_spec (P.exists_le_cap n)

/-- Minimality of `t_*`: fewer rounds would leave too few slots. -/
theorem cap_lt_of_lt_rounds {n s : ℕ} (hs : s < P.rounds n) : P.cap s < n := by
  have := Nat.find_min (P.exists_le_cap n) hs
  omega

end Params

/-- Layouts, initialization and round wiring before attaching a reader. -/
structure Wiring (P : Params) where
  /-- Layout descriptions. -/
  Lay : Type
  /-- The number of wires of a layout; its wires are `Fin (size ℓ)`. -/
  size : Lay → ℕ
  /-- The sign of each wire: `true` for the high sign. -/
  high : (ℓ : Lay) → Fin (size ℓ) → Bool
  /-- The number of baselines `r`. -/
  baselines : Lay → ℕ
  /-- The budgets (Definition 9), as a predicate on a layout and an evaluated state. -/
  Budget : (ℓ : Lay) → (Fin (size ℓ) → Bool) → Prop
  /-- The initial layout when `t` rounds follow (Lemma 11). -/
  initLay : ℕ → Lay
  /-- The initial wiring, reading the `2 C₀` padded slots, `C₀ = P₀ B^t`. -/
  initWiring : (t : ℕ) → Fin (size (initLay t)) → Formula (Fin (2 * P.cap t))
  /-- The layout after one round (Lemma 10), chosen from the layout and the incoming leaf
  counts. -/
  roundLay : (ℓ : Lay) → (Fin (size ℓ) → ℕ) → Lay
  /-- The fixed wiring of one round, chosen from the layout and the incoming leaf counts. -/
  roundWiring : (ℓ : Lay) → (c : Fin (size ℓ) → ℕ) → Fin (size (roundLay ℓ c)) →
    Formula (Fin (size ℓ))

namespace Wiring

variable {P : Params} (K : Wiring P)

/-- State invariants for initialization and a single round. -/
structure Valid : Prop where
  init_baselines : ∀ t, K.baselines (K.initLay t) = P.B ^ t
  init_sound : ∀ (t : ℕ) (p : Fin (2 * P.cap t) → Bool),
    weight p = P.cap t ∨ weight p + 1 = P.cap t →
      K.Budget (K.initLay t) (fun w => (K.initWiring t w).eval p) ∧
      signedDiff (K.high (K.initLay t)) (fun w => (K.initWiring t w).eval p) =
        (weight p : ℤ) - P.cap t
  round_baselines : ∀ ℓ c, K.baselines (K.roundLay ℓ c) = P.d * K.baselines ℓ
  round_sound : ∀ (ℓ : K.Lay) (c : Fin (K.size ℓ) → ℕ) (y : Fin (K.size ℓ) → Bool),
    K.Budget ℓ y → |signedDiff (K.high ℓ) y| ≤ K.baselines ℓ →
      K.Budget (K.roundLay ℓ c) (fun w => (K.roundWiring ℓ c w).eval y) ∧
      signedDiff (K.high (K.roundLay ℓ c)) (fun w => (K.roundWiring ℓ c w).eval y) =
        ((P.B * P.d : ℕ) : ℤ) * signedDiff (K.high ℓ) y

/-- Leaf charges before attaching the reader. -/
structure Charges (κ₀ μ : ℝ) : Prop where
  init_cost : ∀ t, (∑ w, ((K.initWiring t w).leaves : ℝ)) ≤ κ₀ * P.cap t
  round_cost : ∀ (ℓ : K.Lay) (c : Fin (K.size ℓ) → ℕ),
    (∑ w, (((K.roundWiring ℓ c w).charge c : ℕ) : ℝ)) ≤
      ((P.B * P.d : ℕ) : ℝ) * μ * ∑ w, (c w : ℝ)

end Wiring

/-- The wiring with its final reader. -/
structure Construction (P : Params) extends Wiring P where
  /-- The readout formula, chosen from the layout and the incoming leaf counts. -/
  readout : (ℓ : Lay) → (Fin (size ℓ) → ℕ) → Formula (Fin (size ℓ))

namespace Construction

variable {P : Params} (K : Construction P)

/-- What Lemmas 10 and 11 and the readout provide about states. -/
structure Sound : Prop extends Wiring.Valid K.toWiring where
  readout_accept : ∀ (ℓ : K.Lay) (c : Fin (K.size ℓ) → ℕ) (y : Fin (K.size ℓ) → Bool),
    K.Budget ℓ y → signedDiff (K.high ℓ) y = 0 → (K.readout ℓ c).eval y = true
  readout_reject : ∀ (ℓ : K.Lay) (c : Fin (K.size ℓ) → ℕ) (y : Fin (K.size ℓ) → Bool),
    K.Budget ℓ y → signedDiff (K.high ℓ) y = -(K.baselines ℓ : ℤ) →
      (K.readout ℓ c).eval y = false

/-- The cost part: initialization costs at most `κ₀ C₀`, a round charges at most `B d · μ` times
the incoming total (pre-copy multiplier `μ`, then `B d` copies), and the readout has weighted
multiplier `ρ ℓ`. -/
structure CostBound (κ₀ μ : ℝ) (ρ : K.Lay → ℝ) : Prop
    extends Wiring.Charges K.toWiring κ₀ μ where
  readout_cost : ∀ (ℓ : K.Lay) (c : Fin (K.size ℓ) → ℕ),
    (((K.readout ℓ c).charge c : ℕ) : ℝ) ≤ ρ ℓ * ∑ w, (c w : ℝ)

/-- The leaf counts of a family of formulas: the incoming costs of the next stage. -/
def costs {ι α : Type*} (F : ι → Formula α) (i : ι) : ℕ := (F i).leaves

/-- The layout after `s` rounds of a run of `t` rounds, with the formula of each of its wires on
the `2 C₀` padded slots, `C₀ = P₀ B^t`. -/
def stage (t : ℕ) : ℕ → (ℓ : K.Lay) × (Fin (K.size ℓ) → Formula (Fin (2 * P.cap t)))
  | 0 => ⟨K.initLay t, K.initWiring t⟩
  | s + 1 =>
    let st := stage t s
    ⟨K.roundLay st.1 (costs st.2), fun w => (K.roundWiring st.1 (costs st.2) w).subst st.2⟩

/-- The formula on the `2 C₀` padded slots for a run of `t` rounds: the readout of the last
stage. -/
def padded (t : ℕ) : Formula (Fin (2 * P.cap t)) :=
  let st := K.stage t t
  (K.readout st.1 (costs st.2)).subst st.2

/-- The layout that is read out, for input length `n`. -/
def finalLay (n : ℕ) : K.Lay := (K.stage (P.rounds n) (P.rounds n)).1

/-- The builder: pad for the threshold `j + 1`, run `rounds n` rounds, read out. -/
def build : Builder := fun n j =>
  (K.padded (P.rounds n)).subst (padSubst n (P.cap (P.rounds n)) (j.val + 1))

theorem baselines_stage (hK : K.Sound) (t : ℕ) :
    ∀ s, K.baselines (K.stage t s).1 = P.d ^ s * P.B ^ t
  | 0 => by simp [stage, hK.init_baselines]
  | s + 1 => by
    show K.baselines (K.roundLay (K.stage t s).1 (costs (K.stage t s).2)) = _
    rw [hK.round_baselines, baselines_stage hK t s, pow_succ]
    ring

/-- The final layout has `d^{t_*} B^{t_*}` baselines. -/
theorem baselines_finalLay (hK : K.Sound) (n : ℕ) :
    K.baselines (K.finalLay n) = P.d ^ P.rounds n * P.B ^ P.rounds n :=
  K.baselines_stage hK _ _

/-- **The induction of the proof of Theorem 1.** On a word of weight `C₀` or `C₀ - 1`, every
stage up to `t` satisfies the budgets and has signed difference `(B d)^s (weight - C₀)`. -/
theorem stage_sound (hK : K.Sound) {t : ℕ} (p : Fin (2 * P.cap t) → Bool)
    (hp : weight p = P.cap t ∨ weight p + 1 = P.cap t) :
    ∀ s, s ≤ t →
      K.Budget (K.stage t s).1 (fun w => ((K.stage t s).2 w).eval p) ∧
      signedDiff (K.high (K.stage t s).1) (fun w => ((K.stage t s).2 w).eval p) =
        ((P.B * P.d : ℕ) : ℤ) ^ s * ((weight p : ℤ) - P.cap t)
  | 0, _ => by
    obtain ⟨h1, h2⟩ := hK.init_sound t p hp
    refine ⟨h1, ?_⟩
    show signedDiff (K.high (K.initLay t)) (fun w => (K.initWiring t w).eval p) = _
    rw [h2]
    ring
  | s + 1, hs => by
    obtain ⟨hB, hσ⟩ := stage_sound hK p hp s (by omega)
    have hbound : |signedDiff (K.high (K.stage t s).1) (fun w => ((K.stage t s).2 w).eval p)| ≤
        (K.baselines (K.stage t s).1 : ℤ) := by
      rw [hσ, baselines_stage K hK t s]
      rcases hp with hp | hp
      · rw [hp, sub_self, mul_zero, abs_zero]
        positivity
      · have he : (weight p : ℤ) - P.cap t = -1 := by omega
        rw [he, mul_neg_one, abs_neg, abs_of_nonneg (by positivity)]
        have hpow : (P.B * P.d) ^ s ≤ P.d ^ s * P.B ^ t := by
          rw [Nat.mul_pow, Nat.mul_comm (P.d ^ s)]
          exact Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by have := P.two_le_B; omega) (by omega))
        exact_mod_cast hpow
    obtain ⟨hB', hσ'⟩ :=
      hK.round_sound (K.stage t s).1 (costs (K.stage t s).2) _ hB hbound
    show K.Budget (K.roundLay (K.stage t s).1 (costs (K.stage t s).2))
          (fun w => ((K.roundWiring (K.stage t s).1 (costs (K.stage t s).2) w).subst
            (K.stage t s).2).eval p) ∧
        signedDiff (K.high (K.roundLay (K.stage t s).1 (costs (K.stage t s).2)))
          (fun w => ((K.roundWiring (K.stage t s).1 (costs (K.stage t s).2) w).subst
            (K.stage t s).2).eval p) = _
    simp only [eval_subst]
    refine ⟨hB', ?_⟩
    rw [hσ', hσ, pow_succ]
    ring

/-- The padded formula decides `weight ≥ C₀` on every word of the `2 C₀` slots. -/
theorem eval_padded (hK : K.Sound) (t : ℕ) (p : Fin (2 * P.cap t) → Bool) :
    (K.padded t).eval p = decide (P.cap t ≤ weight p) := by
  refine eval_eq_decide_of_critical (K.padded t) (P.one_le_cap t) (by omega) ?_ ?_ p
  · intro q hq
    obtain ⟨hB, hσ⟩ := K.stage_sound hK q (Or.inl hq) t le_rfl
    show ((K.readout (K.stage t t).1 (costs (K.stage t t).2)).subst (K.stage t t).2).eval q = true
    rw [eval_subst]
    refine hK.readout_accept _ _ _ hB ?_
    rw [hσ, hq, sub_self, mul_zero]
  · intro q hq
    obtain ⟨hB, hσ⟩ := K.stage_sound hK q (Or.inr hq) t le_rfl
    show ((K.readout (K.stage t t).1 (costs (K.stage t t).2)).subst (K.stage t t).2).eval q = false
    rw [eval_subst]
    refine hK.readout_reject _ _ _ hB ?_
    have he : (weight q : ℤ) - P.cap t = -1 := by omega
    rw [hσ, he, baselines_stage K hK t t]
    push_cast
    ring

/-- **The conditional global theorem, correctness.** A construction meeting `Sound` gives a
correct builder: `K.build n j` computes the threshold `j + 1` on every input. -/
theorem correct (hK : K.Sound) : Correct K.build := by
  intro n j x
  have hn : n ≤ P.cap (P.rounds n) := P.le_cap_rounds n
  exact eval_subst_padSubst hn (by omega) (K.padded (P.rounds n)) (K.eval_padded hK _) x

/-- The total leaf count of a stage: `(B d μ)^s κ₀ C₀` at most. -/
theorem stage_cost {κ₀ μ : ℝ} {ρ : K.Lay → ℝ} (hK : K.CostBound κ₀ μ ρ) (hμ : 0 ≤ μ) (t : ℕ) :
    ∀ s, (∑ w, (((K.stage t s).2 w).leaves : ℝ)) ≤
      (((P.B * P.d : ℕ) : ℝ) * μ) ^ s * (κ₀ * P.cap t)
  | 0 => by
    show (∑ w, ((K.initWiring t w).leaves : ℝ)) ≤ (((P.B * P.d : ℕ) : ℝ) * μ) ^ 0 * (κ₀ * P.cap t)
    rw [pow_zero, one_mul]
    exact hK.init_cost t
  | s + 1 => by
    have ih := stage_cost hK hμ t s
    have hr := hK.round_cost (K.stage t s).1 (costs (K.stage t s).2)
    have hsum : (∑ w, (((K.stage t (s + 1)).2 w).leaves : ℝ)) =
        ∑ w, (((K.roundWiring (K.stage t s).1 (costs (K.stage t s).2) w).charge
          (costs (K.stage t s).2) : ℕ) : ℝ) := by
      show (∑ w, (((K.roundWiring (K.stage t s).1 (costs (K.stage t s).2) w).subst
        (K.stage t s).2).leaves : ℝ)) = _
      simp only [leaves_subst]
      rfl
    rw [hsum]
    calc _ ≤ ((P.B * P.d : ℕ) : ℝ) * μ * ∑ w, (costs (K.stage t s).2 w : ℝ) := hr
      _ ≤ ((P.B * P.d : ℕ) : ℝ) * μ *
            ((((P.B * P.d : ℕ) : ℝ) * μ) ^ s * (κ₀ * P.cap t)) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (by positivity) hμ)
      _ = _ := by ring

theorem leaves_padded_le {κ₀ μ : ℝ} {ρ : K.Lay → ℝ} (hK : K.CostBound κ₀ μ ρ) (hμ : 0 ≤ μ)
    (hρ : ∀ ℓ, 0 ≤ ρ ℓ) (t : ℕ) :
    ((K.padded t).leaves : ℝ) ≤
      ρ (K.stage t t).1 * (((P.B * P.d : ℕ) : ℝ) * μ) ^ t * (κ₀ * P.cap t) := by
  have hr := hK.readout_cost (K.stage t t).1 (costs (K.stage t t).2)
  have hs := K.stage_cost hK hμ t t
  have h1 : ((K.padded t).leaves : ℝ) =
      (((K.readout (K.stage t t).1 (costs (K.stage t t).2)).charge
        (costs (K.stage t t).2) : ℕ) : ℝ) := by
    simp only [padded, leaves_subst]
    rfl
  rw [h1]
  calc _ ≤ ρ (K.stage t t).1 * ∑ w, (costs (K.stage t t).2 w : ℝ) := hr
    _ ≤ ρ (K.stage t t).1 * ((((P.B * P.d : ℕ) : ℝ) * μ) ^ t * (κ₀ * P.cap t)) :=
        mul_le_mul_of_nonneg_left hs (hρ _)
    _ = _ := by ring

/-- **The conditional global theorem, size.** Under the cost bound,
`leaves (K.build n j) ≤ ρ(final layout) · (B d μ)^{t_*} · κ₀ C₀`, where `t_* = rounds n` and
`C₀ = P₀ B^{t_*}`. -/
theorem leaves_build_le {κ₀ μ : ℝ} {ρ : K.Lay → ℝ} (hK : K.CostBound κ₀ μ ρ) (hμ : 0 ≤ μ)
    (hρ : ∀ ℓ, 0 ≤ ρ ℓ) (n : ℕ) (j : Fin n) :
    ((K.build n j).leaves : ℝ) ≤
      ρ (K.finalLay n) * (((P.B * P.d : ℕ) : ℝ) * μ) ^ P.rounds n *
        (κ₀ * P.cap (P.rounds n)) := by
  have h1 :=
    leaves_subst_padSubst_le n (P.cap (P.rounds n)) (j.val + 1) (K.padded (P.rounds n))
  calc ((K.build n j).leaves : ℝ) ≤ (K.padded (P.rounds n)).leaves := by exact_mod_cast h1
    _ ≤ _ := K.leaves_padded_le hK hμ hρ _

end Construction

end ExplicitMajority.Global
