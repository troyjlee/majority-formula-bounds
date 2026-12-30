import ExplicitMajority.Return.Cost
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The price of a returned block

Manuscript, Lemma 9, equation (price), and the pressure parameters of equation (pressure). With
`m_j = leaves_j / q`, suppose `β, ω ≥ 0` satisfy

  `Σ_j (m_j / (q^γ d_j^β))^{1/(1+β)} ≤ 1`   and   `Σ_j (m_j / (q d_j)^ω)^{1/(1+ω)} ≤ 1`.

(The manuscript defines `β_q` and `ω_q` by equality. Every larger `ω` also satisfies the second
inequality, since each of its terms is nonincreasing in `ω` (`q d_j m_j = d_j leaves_j` is `0` or
at least `1`). A smaller `β` satisfies the first inequality when
`m_j d_j < q^γ` for every `j`, as for the manuscript's digits, but not for every digit operation:
the theorem assumes the inequality itself.) One multinomial term of the `t`-th power gives
`N_h ∏_j m_j^{h_j} ≤ q^{γt} C_h^{-β}` and `N_h ∏_j m_j^{h_j} ≤ (q^t/C_h)^ω`
(`numWords_mul_wordMult_le_beta`, `numWords_mul_wordMult_le_omega`). A sorted stop has
`C_h ≥ A` and pays `C₀ L'^γ log²(2L')`, so its histogram group costs at most
`C₀ log²(2P) P^γ A^{-β}`; an individual stop below the root has a parent that continued, so
`q^t / C_h ≤ q d_max P / A`; an individual root has multiplier `1` (a sorted root is a sorted
stop). The
proof counts cost groups `(depth, histogram, kind)`, at most `2 (S + 1)^{q+1}` of them. These are
not the error types of `Error.lean`, whose rank bands `[ρ, 2ρ)` are counted separately (with
dyadic `ρ` when several bands are used together).
Hence the multiplier in the bound of `totalCost_bestRots_le` (the factor before `Σ c`) is at most
`2 (S+1)^{q+1} · max(1, C₀ log²(2P) P^γ A^{-β}, (q d_max P/A)^ω)` with `P = q^S`
(`retBound_le_price`), and the total cost is at most that multiplier times `Σ c`. For `P ≍ D^λ` and `A = D^θ` this is the manuscript's
`D^{price_q(λ,θ)} T^{O(1)}`.
-/

namespace ExplicitMajority

open Formula

variable {q : ℕ}

theorem prod_rpow_pow (f : Fin q → ℝ) (hf : ∀ j, 0 ≤ f j) (r : ℝ) (h : Fin q → ℕ) :
    ∏ j, (f j ^ r) ^ h j = (∏ j, f j ^ h j) ^ r := by
  rw [← Real.finsetProd_rpow _ _ fun j _ => pow_nonneg (hf j) _]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hf j), ← Real.rpow_natCast, ← Real.rpow_mul (hf j),
    mul_comm]

/-- **The pressure lemma.** From `Σ_j a_j^{1/(1+β)} ≤ 1` (with `a ≥ 0`, `β ≥ 0`), one term of the
multinomial expansion gives `N_h^{1+β} ∏_j a_j^{h_j} ≤ 1`. -/
theorem numWords_rpow_mul_prod_le (a : Fin q → ℝ) (ha : ∀ j, 0 ≤ a j) {β : ℝ} (hβ : 0 ≤ β)
    (hp : ∑ j, a j ^ (1 / (1 + β)) ≤ 1) (t : ℕ) (h : Fin q → ℕ) :
    (numWords t h : ℝ) ^ (1 + β) * ∏ j, a j ^ h j ≤ 1 := by
  have h1β : 0 < 1 + β := by linarith
  have hψ : ∀ j, 0 ≤ a j ^ (1 / (1 + β)) := fun j => Real.rpow_nonneg (ha j) _
  have hmult := numWords_mul_prod_pow_le t h (fun j => a j ^ (1 / (1 + β))) hψ
  have hsum0 : 0 ≤ ∑ j, a j ^ (1 / (1 + β)) := Finset.sum_nonneg fun j _ => hψ j
  have hle1 : (∑ j, a j ^ (1 / (1 + β))) ^ t ≤ 1 := pow_le_one₀ hsum0 hp
  have hX0 : 0 ≤ ∏ j, a j ^ h j := Finset.prod_nonneg fun j _ => pow_nonneg (ha j) _
  rw [prod_rpow_pow a ha] at hmult
  have hNX : (numWords t h : ℝ) * (∏ j, a j ^ h j) ^ (1 / (1 + β)) ≤ 1 := hmult.trans hle1
  have hN0 : (0 : ℝ) ≤ numWords t h := Nat.cast_nonneg _
  have key : ((numWords t h : ℝ) * (∏ j, a j ^ h j) ^ (1 / (1 + β))) ^ (1 + β) ≤ 1 := by
    calc ((numWords t h : ℝ) * (∏ j, a j ^ h j) ^ (1 / (1 + β))) ^ (1 + β) ≤ 1 ^ (1 + β) :=
          Real.rpow_le_rpow (mul_nonneg hN0 (Real.rpow_nonneg hX0 _)) hNX h1β.le
      _ = 1 := Real.one_rpow _
  rw [Real.mul_rpow hN0 (Real.rpow_nonneg hX0 _), ← Real.rpow_mul hX0,
    show 1 / (1 + β) * (1 + β) = 1 by field_simp, Real.rpow_one] at key
  exact key

theorem wordMult_cast (D : DigitOp (Fin q)) (h : Fin q → ℕ) :
    (wordMult D h : ℝ) = ∏ j, ((D.f j).leaves / q : ℝ) ^ h j := by
  simp [wordMult]

theorem wordMult_nonneg (D : DigitOp (Fin q)) (h : Fin q → ℕ) : (0 : ℝ) ≤ wordMult D h := by
  rw [wordMult_cast]
  exact Finset.prod_nonneg fun j _ => by positivity

theorem histC_cast (d : Fin q → ℕ) (t : ℕ) (h : Fin q → ℕ) :
    (histC d t h : ℝ) = (numWords t h : ℝ) / (histWeight d h : ℝ) := by
  simp [histC]

theorem prod_div_pow (x y : Fin q → ℝ) (h : Fin q → ℕ) :
    ∏ j, (x j / y j) ^ h j = (∏ j, x j ^ h j) / ∏ j, y j ^ h j := by
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ => div_pow _ _ _

theorem prod_natCast_rpow_pow (d : Fin q → ℕ) (r : ℝ) (h : Fin q → ℕ) :
    ∏ j, ((d j : ℝ) ^ r) ^ h j = ((histWeight d h : ℕ) : ℝ) ^ r := by
  rw [prod_rpow_pow (fun j => (d j : ℝ)) (fun j => Nat.cast_nonneg _)]
  simp [histWeight]

theorem prod_const_pow_eq (x : ℝ) (h : Fin q → ℕ) (t : ℕ) (hs : ∑ j, h j = t) :
    ∏ j, x ^ h j = x ^ t := by
  rw [Finset.prod_pow_eq_pow_sum, hs]

/-- **The first pressure bound**: `N_h ∏_j m_j^{h_j} ≤ (q^t)^γ C_h^{-β}`. -/
theorem numWords_mul_wordMult_le_beta [NeZero q] (D : DigitOp (Fin q)) {β : ℝ} (hβ : 0 ≤ β)
    (hp : ∑ j, (((D.f j).leaves / q : ℝ) / ((q : ℝ) ^ γ * (D.d j : ℝ) ^ β)) ^ (1 / (1 + β)) ≤ 1)
    (t : ℕ) (h : Fin q → ℕ) (hs : ∑ j, h j = t) :
    (numWords t h : ℝ) * (wordMult D h : ℝ) ≤ ((q : ℝ) ^ t) ^ γ * (histC D.d t h : ℝ) ^ (-β) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < numWords t h := by exact_mod_cast one_le_numWords t h hs
  have hW : (0 : ℝ) < histWeight D.d h := by exact_mod_cast histWeight_pos D.one_le_d h
  have hd : ∀ j, (0 : ℝ) < D.d j := fun j => by exact_mod_cast D.one_le_d j
  have hden : ∀ j, 0 < (q : ℝ) ^ γ * (D.d j : ℝ) ^ β := fun j =>
    mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos (hd j) _)
  have key := numWords_rpow_mul_prod_le _ (fun j => div_nonneg (by positivity) (hden j).le) hβ hp
    t h
  rw [prod_div_pow, Finset.prod_congr rfl fun j _ => mul_pow ((q : ℝ) ^ γ) ((D.d j : ℝ) ^ β) (h j),
    Finset.prod_mul_distrib, prod_const_pow_eq _ h t hs, prod_natCast_rpow_pow,
    ← wordMult_cast] at key
  have hqt : ((q : ℝ) ^ γ) ^ t = ((q : ℝ) ^ t) ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      mul_comm]
  rw [hqt] at key
  have hP : 0 < ((q : ℝ) ^ t) ^ γ * ((histWeight D.d h : ℕ) : ℝ) ^ β := by positivity
  rw [mul_div_assoc', div_le_one hP] at key
  -- key : N^{1+β} · W ≤ (q^t)^γ · d_h^β
  rw [histC_cast, Real.div_rpow hN.le hW.le, Real.rpow_neg hN.le, Real.rpow_neg hW.le,
    inv_div_inv]
  rw [Real.rpow_add hN, Real.rpow_one] at key
  have hNb : 0 < (numWords t h : ℝ) ^ β := Real.rpow_pos_of_pos hN β
  rw [mul_div_assoc', le_div_iff₀ hNb]
  linarith [key]

/-- **The second pressure bound**: `N_h ∏_j m_j^{h_j} ≤ (q^t / C_h)^ω`. -/
theorem numWords_mul_wordMult_le_omega [NeZero q] (D : DigitOp (Fin q)) {ω : ℝ} (hω : 0 ≤ ω)
    (hp : ∑ j, (((D.f j).leaves / q : ℝ) / ((q : ℝ) * D.d j) ^ ω) ^ (1 / (1 + ω)) ≤ 1)
    (t : ℕ) (h : Fin q → ℕ) (hs : ∑ j, h j = t) :
    (numWords t h : ℝ) * (wordMult D h : ℝ) ≤ ((q : ℝ) ^ t / (histC D.d t h : ℝ)) ^ ω := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < numWords t h := by exact_mod_cast one_le_numWords t h hs
  have hW : (0 : ℝ) < histWeight D.d h := by exact_mod_cast histWeight_pos D.one_le_d h
  have hd : ∀ j, (0 : ℝ) < D.d j := fun j => by exact_mod_cast D.one_le_d j
  have hden : ∀ j, 0 < ((q : ℝ) * D.d j) ^ ω := fun j =>
    Real.rpow_pos_of_pos (mul_pos hq (hd j)) _
  have key := numWords_rpow_mul_prod_le _ (fun j => div_nonneg (by positivity) (hden j).le) hω hp
    t h
  have hprod : ∏ j, (((q : ℝ) * D.d j) ^ ω) ^ h j = ((q : ℝ) ^ t * histWeight D.d h) ^ ω := by
    rw [prod_rpow_pow (fun j => (q : ℝ) * D.d j) (fun j => (mul_pos hq (hd j)).le)]
    congr 1
    rw [Finset.prod_congr rfl fun j _ => mul_pow (q : ℝ) (D.d j : ℝ) (h j), Finset.prod_mul_distrib,
      prod_const_pow_eq _ h t hs]
    simp [histWeight]
  rw [prod_div_pow, hprod, ← wordMult_cast] at key
  have hP : 0 < ((q : ℝ) ^ t * histWeight D.d h) ^ ω := Real.rpow_pos_of_pos (by positivity) _
  rw [mul_div_assoc', div_le_one hP, Real.rpow_add hN, Real.rpow_one] at key
  have hbase : (q : ℝ) ^ t / (histC D.d t h : ℝ) = (q : ℝ) ^ t * histWeight D.d h / numWords t h := by
    rw [histC_cast]
    field_simp
  rw [hbase, Real.div_rpow (by positivity) hN.le]
  have hNw : 0 < (numWords t h : ℝ) ^ ω := Real.rpow_pos_of_pos hN ω
  rw [le_div_iff₀ hNw]
  linarith [key]

/-- The averaged cost of the stopped nodes with depth `t`, histogram `h` and kind `b` (a function
of the type alone). -/
theorem price_term [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) (hA : 1 ≤ A) (S : ℕ) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (dm : ℕ) (hdm : ∀ j, D.d j ≤ dm) {β ω : ℝ} (hβ : 0 ≤ β) (hω : 0 ≤ ω)
    (hpβ : ∑ j, (((D.f j).leaves / q : ℝ) / ((q : ℝ) ^ γ * (D.d j : ℝ) ^ β)) ^ (1 / (1 + β)) ≤ 1)
    (hpω : ∑ j, (((D.f j).leaves / q : ℝ) / ((q : ℝ) * D.d j) ^ ω) ^ (1 / (1 + ω)) ≤ 1)
    (τ : ℕ × (Fin q → ℕ) × Bool × ℕ) (hτ : τ ∈ returnShapes D.d A S 0 0) :
    (numWords τ.1 τ.2.1 : ℝ) * ((wordMult D τ.2.1 : ℝ) *
        if τ.2.2.1 then C₀ * ((q ^ τ.2.2.2 : ℕ) : ℝ) ^ γ *
          Real.log (2 * ((q ^ τ.2.2.2 : ℕ) : ℝ)) ^ 2 else 1) ≤
      max 1 (max (C₀ * Real.log (2 * ((q ^ S : ℕ) : ℝ)) ^ 2 * ((q ^ S : ℕ) : ℝ) ^ γ *
        (A : ℝ) ^ (-β)) (((q : ℝ) * dm * ((q ^ S : ℕ) : ℝ) / A) ^ ω)) := by
  obtain ⟨t, h, b, rem⟩ := τ
  have hdepth := depth_returnShapes D.d A S 0 0 _ hτ
  simp only [zero_add] at hdepth
  have hs : ∑ j, h j = t := sum_hist_returnShapes D.d A S 0 0 (by simp) _ hτ
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hA0 : (0 : ℚ) < A := by linarith
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA0
  have hN0 : (0 : ℝ) ≤ numWords t h := Nat.cast_nonneg _
  have hW0 := wordMult_nonneg D h
  cases b
  · -- an individual stop
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have h0 : h = 0 := by
        funext j
        have := Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ j)
        simp only [Pi.zero_apply]
        omega
      subst h0
      rw [numWords_zero 0 rfl]
      simp [wordMult]
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      refine (numWords_mul_wordMult_le_omega D hω hpω t h hs).trans ?_
      have hpar := parent_returnShapes D.d A D.one_le_d dm hdm S 0 0 (by simp)
        (fun h1 => absurd h1 (by omega)) _ hτ ht
      simp only [zero_add] at hpar
      have hC := histC_pos D.one_le_d t h hs
      have hbase0 : (0 : ℝ) ≤ (q : ℝ) ^ t / (histC D.d t h : ℝ) := by
        have : (0 : ℝ) < (histC D.d t h : ℝ) := by exact_mod_cast hC
        positivity
      apply Real.rpow_le_rpow hbase0 _ hω
      have := (Rat.cast_le (K := ℝ)).mpr hpar
      push_cast at this
      push_cast
      exact this
  · -- a sorted stop
    simp only [↓reduceIte]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hrem : rem = S - t := by omega
    subst hrem
    have hCA := sorted_returnShapes D.d A S 0 0 _ hτ rfl
    have hC := histC_pos D.one_le_d t h hs
    have hCr : (0 : ℝ) < (histC D.d t h : ℝ) := by exact_mod_cast hC
    have hCAr : (A : ℝ) ≤ (histC D.d t h : ℝ) := by exact_mod_cast hCA
    have hβbound := numWords_mul_wordMult_le_beta D hβ hpβ t h hs
    have hL1 : (1 : ℝ) ≤ ((q ^ (S - t) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hq1
    have hLP : ((q ^ (S - t) : ℕ) : ℝ) ≤ ((q ^ S : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hq1 (Nat.sub_le S t)
    have hlog : Real.log (2 * ((q ^ (S - t) : ℕ) : ℝ)) ^ 2 ≤ Real.log (2 * ((q ^ S : ℕ) : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      exact Real.log_le_log (by linarith) (by linarith)
    have hpow : ((q : ℝ) ^ t) ^ γ * ((q ^ (S - t) : ℕ) : ℝ) ^ γ = ((q ^ S : ℕ) : ℝ) ^ γ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hCβ : (histC D.d t h : ℝ) ^ (-β) ≤ (A : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hAr hCAr (by linarith)
    have hLγ : (0 : ℝ) ≤ ((q ^ (S - t) : ℕ) : ℝ) ^ γ := Real.rpow_nonneg (by positivity) _
    have hl0 : (0 : ℝ) ≤ Real.log (2 * ((q ^ (S - t) : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    calc (numWords t h : ℝ) * ((wordMult D h : ℝ) * (C₀ * ((q ^ (S - t) : ℕ) : ℝ) ^ γ *
          Real.log (2 * ((q ^ (S - t) : ℕ) : ℝ)) ^ 2))
        = C₀ * Real.log (2 * ((q ^ (S - t) : ℕ) : ℝ)) ^ 2 * ((q ^ (S - t) : ℕ) : ℝ) ^ γ *
            ((numWords t h : ℝ) * (wordMult D h : ℝ)) := by ring
      _ ≤ C₀ * Real.log (2 * ((q ^ (S - t) : ℕ) : ℝ)) ^ 2 * ((q ^ (S - t) : ℕ) : ℝ) ^ γ *
            (((q : ℝ) ^ t) ^ γ * (histC D.d t h : ℝ) ^ (-β)) := by gcongr
      _ = C₀ * Real.log (2 * ((q ^ (S - t) : ℕ) : ℝ)) ^ 2 * ((q ^ S : ℕ) : ℝ) ^ γ *
            (histC D.d t h : ℝ) ^ (-β) := by rw [← hpow]; ring
      _ ≤ C₀ * Real.log (2 * ((q ^ S : ℕ) : ℝ)) ^ 2 * ((q ^ S : ℕ) : ℝ) ^ γ * (A : ℝ) ^ (-β) := by
          have hP : (0 : ℝ) ≤ ((q ^ S : ℕ) : ℝ) ^ γ := Real.rpow_nonneg (by positivity) _
          have hCβ0 : (0 : ℝ) ≤ (histC D.d t h : ℝ) ^ (-β) := Real.rpow_nonneg hCr.le _
          gcongr

/-- **The price of a returned block.** Under the pressure inequalities for `β, ω ≥ 0`, the cost bound
of `totalCost_bestRots_le` is at most `2 (S+1)^{q+1} · max(1, C₀ log²(2P) P^γ A^{-β},
(q d_max P / A)^ω)` with `P = q^S`, for every `C₀ ≥ 0`, `A ≥ 1` and bound `d_max` on the
weights. -/
theorem retBound_le_price [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) (hA : 1 ≤ A) (S : ℕ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (dm : ℕ) (hdm : ∀ j, D.d j ≤ dm) {β ω : ℝ} (hβ : 0 ≤ β) (hω : 0 ≤ ω)
    (hpβ : ∑ j, (((D.f j).leaves / q : ℝ) / ((q : ℝ) ^ γ * (D.d j : ℝ) ^ β)) ^ (1 / (1 + β)) ≤ 1)
    (hpω : ∑ j, (((D.f j).leaves / q : ℝ) / ((q : ℝ) * D.d j) ^ ω) ^ (1 / (1 + ω)) ≤ 1) :
    ((returnShapes D.d A S 0 0).map fun τ => (wordMult D τ.2.1 : ℝ) *
        if τ.2.2.1 then C₀ * ((q ^ τ.2.2.2 : ℕ) : ℝ) ^ γ *
          Real.log (2 * ((q ^ τ.2.2.2 : ℕ) : ℝ)) ^ 2 else 1).sum ≤
      2 * ((S : ℝ) + 1) ^ (q + 1) * max 1 (max
        (C₀ * Real.log (2 * ((q ^ S : ℕ) : ℝ)) ^ 2 * ((q ^ S : ℕ) : ℝ) ^ γ * (A : ℝ) ^ (-β))
        (((q : ℝ) * dm * ((q ^ S : ℕ) : ℝ) / A) ^ ω)) := by
  set L := returnShapes D.d A S 0 0
  set M := max 1 (max (C₀ * Real.log (2 * ((q ^ S : ℕ) : ℝ)) ^ 2 * ((q ^ S : ℕ) : ℝ) ^ γ *
    (A : ℝ) ^ (-β)) (((q : ℝ) * dm * ((q ^ S : ℕ) : ℝ) / A) ^ ω))
  have hM1 : 1 ≤ M := le_max_left _ _
  set key : ℕ × (Fin q → ℕ) × Bool × ℕ → ℕ × (Fin q → ℕ) × Bool := fun τ => (τ.1, τ.2.1, τ.2.2.1)
  set F : ℕ × (Fin q → ℕ) × Bool → ℝ := fun k => (wordMult D k.2.1 : ℝ) *
    if k.2.2 then C₀ * ((q ^ (S - k.1) : ℕ) : ℝ) ^ γ *
      Real.log (2 * ((q ^ (S - k.1) : ℕ) : ℝ)) ^ 2 else 1
  have hF0 : ∀ k, 0 ≤ F k := by
    intro k
    simp only [F]
    have := wordMult_nonneg D k.2.1
    split_ifs
    · have := Real.rpow_nonneg (Nat.cast_nonneg (q ^ (S - k.1))) γ
      positivity
    · linarith
  have hfF : ∀ τ ∈ L, ((wordMult D τ.2.1 : ℝ) * if τ.2.2.1 then C₀ * ((q ^ τ.2.2.2 : ℕ) : ℝ) ^ γ *
      Real.log (2 * ((q ^ τ.2.2.2 : ℕ) : ℝ)) ^ 2 else 1) = F (key τ) := by
    intro τ hτ
    have := (depth_returnShapes D.d A S 0 0 τ hτ).1
    have hrem : τ.2.2.2 = S - τ.1 := by omega
    simp only [F, key, hrem]
  rw [List.map_congr_left hfF,
    show (L.map fun a => F (key a)) = (L.map key).map F by rw [List.map_map]; rfl,
    Finset.sum_list_map_count]
  -- every type occurs at most `N_h` times and costs at most `M / N_h` per occurrence
  have hterm : ∀ k ∈ (L.map key).toFinset, (L.map key).count k • F k ≤ M := by
    intro k hk
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have hcount : (L.map key).count (key τ) ≤ numWords τ.1 τ.2.1 := by
      have h1 := count_returnShapes_le D.d A S 0 0 τ.1 τ.2.1 (Nat.zero_le _)
      rw [Nat.sub_zero, extWords_zero_hist] at h1
      refine le_trans ?_ h1
      rw [List.count_eq_countP, List.countP_map, ← List.countP_eq_length_filter]
      exact List.countP_mono_left fun σ _ hσ => by
        simp only [Function.comp_apply, beq_iff_eq, key, Prod.mk.injEq] at hσ
        simp only [decide_eq_true_eq]
        exact ⟨hσ.1, hσ.2.1⟩
    have hp := price_term D A hA S hC₀ dm hdm hβ hω hpβ hpω τ hτ
    rw [hfF τ hτ] at hp
    rw [nsmul_eq_mul]
    calc ((L.map key).count (key τ) : ℝ) * F (key τ) ≤ (numWords τ.1 τ.2.1 : ℝ) * F (key τ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (hF0 _)
      _ ≤ M := hp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  -- the number of types
  have hcard : ((L.map key).toFinset.card : ℝ) ≤ 2 * ((S : ℝ) + 1) ^ (q + 1) := by
    set all := (Finset.range (S + 1)) ×ˢ ((Fintype.piFinset fun _ : Fin q => Finset.range (S + 1)) ×ˢ
      (Finset.univ : Finset Bool))
    have hsub : (L.map key).toFinset ⊆ all := by
      intro k hk
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
      have hd := (depth_returnShapes D.d A S 0 0 τ hτ).1
      have hs := sum_hist_returnShapes D.d A S 0 0 (by simp) τ hτ
      simp only [all, key, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
        Finset.mem_univ, and_true]
      refine ⟨by omega, fun j => ?_⟩
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (τ.2.1 i)) (Finset.mem_univ j)
      omega
    have hall : all.card = (S + 1) * ((S + 1) ^ q * 2) := by
      simp [all, Finset.card_product, Fintype.card_piFinset]
    have := Finset.card_le_card hsub
    rw [hall] at this
    have hc : ((L.map key).toFinset.card : ℝ) ≤ ((S + 1) * ((S + 1) ^ q * 2) : ℕ) := by
      exact_mod_cast this
    push_cast at hc
    calc ((L.map key).toFinset.card : ℝ) ≤ ((S : ℝ) + 1) * (((S : ℝ) + 1) ^ q * 2) := hc
      _ = 2 * ((S : ℝ) + 1) ^ (q + 1) := by ring
  have hM0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  exact mul_le_mul_of_nonneg_right hcard hM0

end ExplicitMajority
