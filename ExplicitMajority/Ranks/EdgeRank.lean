import ExplicitMajority.Ranks.Sample

/-!
# Lemma 4: edge ranks and thresholds

Manuscript, Lemma 4 (Ranks near an end), its first and last formulas.
* `exists_edgeRank`: every threshold `[θ ≤ |x|]` on `Q` bits has a formula with
  `O(Q h^(γ-1) log²(2Q))` leaves, where `h = min θ (Q + 1 - θ)` is the distance to the nearer
  end. For `h ≤ (Q + 1)/2` and `h ≥ 2` this is Boppana's argument (`exists_lowRank`): the OR of
  `⌈Q/h⌉` samples has acceptance gap at least `1/(21 h)` between the weights `h - 1` and `h`,
  the two boundary layers have at most `(2Q)^h` inputs, Lemma 3 gives a formula correct on them,
  and monotonicity extends it to all inputs. The case `h = 1` is an OR, and the other end follows
  by duality.
* `exists_threshold_le_pow`: every threshold has a formula with `O(Q^γ)` leaves. One sample is a
  seed with gap `1/Q`, and there are at most `2^(Q+1)` boundary inputs.
-/

namespace ExplicitMajority

open Formula RandFormula

/-- The OR of all inputs computes `[1 ≤ |x|]` with `Q` leaves. -/
theorem eval_bigOr_vars {Q : ℕ} (x : Fin Q → Bool) :
    (bigOr (List.ofFn fun i : Fin Q => Formula.var i)).eval x = decide (1 ≤ weight x) := by
  rw [eval_bigOr]
  have hw : 1 ≤ weight x ↔ ∃ i, x i = true := by
    rw [weight, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  by_cases h : ∃ i, x i = true
  · obtain ⟨i, hi⟩ := h
    rw [decide_eq_true (hw.mpr ⟨i, hi⟩)]
    exact List.any_eq_true.mpr ⟨Formula.var i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  · rw [decide_eq_false (fun h' => h (hw.mp h')), Bool.eq_false_iff]
    intro hc
    obtain ⟨g, hg, hgx⟩ := List.any_eq_true.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact h ⟨i, hgx⟩

theorem leaves_bigOr_vars (Q : ℕ) :
    (bigOr (List.ofFn fun i : Fin Q => Formula.var i)).leaves = Q := by
  rw [leaves_bigOr_ofFn]
  simp

/-- The gap of Boppana's seed: for `2 ≤ h` and `2h ≤ Q + 1`, the OR of `k = ⌈Q/h⌉` samples
accepts weight `h` with probability at least `1/(21 h)` more than weight `h - 1`. -/
theorem boppana_gap {Q h : ℕ} (hh : 2 ≤ h) (hhQ : 2 * h ≤ Q + 1) :
    1 / (21 * (h : ℝ)) ≤ (1 - ((h : ℝ) - 1) / Q) ^ ((Q + h - 1) / h) -
      (1 - (h : ℝ) / Q) ^ ((Q + h - 1) / h) := by
  set k := (Q + h - 1) / h with hk
  have hh0 : 0 < h := by omega
  have hkh1 : Q ≤ k * h := by
    have := Nat.lt_div_mul_add (a := Q + h - 1) hh0
    rw [← hk] at this
    omega
  have hkh2 : k * h ≤ Q + h - 1 := by
    rw [hk]
    exact Nat.div_mul_le_self _ _
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hkh1
      omega
    · exact h0
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hQ : (0 : ℝ) < Q := by
    have : 0 < Q := by omega
    exact_mod_cast this
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hhQ' : 2 * (h : ℝ) ≤ Q + 1 := by exact_mod_cast hhQ
  have hkh1' : (Q : ℝ) ≤ (k' + 1 : ℕ) * h := by
    rw [← hk']
    exact_mod_cast hkh1
  have hk'h : (k' : ℝ) * h ≤ Q := by
    have : k' * h ≤ Q := by
      have := hkh2
      rw [hk'] at this
      rw [Nat.add_mul, one_mul] at this
      omega
    exact_mod_cast this
  set b : ℝ := 1 - h / Q with hb
  set a : ℝ := 1 - ((h : ℝ) - 1) / Q with ha
  have hb0 : 0 ≤ b := by
    rw [hb, sub_nonneg, div_le_one hQ]
    linarith
  have hab : a - b = 1 / Q := by
    rw [ha, hb]
    field_simp
    ring
  have hba : b ≤ a := by
    have : (0 : ℝ) ≤ 1 / Q := by positivity
    linarith
  have hinc := pow_sub_pow_ge hb0 hba k'
  have hy : (h : ℝ) / Q ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have hbk : 1 / 21 ≤ b ^ k' := by
    refine one_sub_pow_ge (by positivity) hy k' ?_
    rw [mul_div_assoc', div_le_one hQ]
    exact hk'h
  have hkQ : 1 / (h : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) / Q := by
    rw [div_le_div_iff₀ (by positivity) hQ]
    linarith
  rw [hk']
  calc 1 / (21 * (h : ℝ)) = 1 / h * (1 / 21) := by ring
    _ ≤ ((k' + 1 : ℕ) : ℝ) / Q * b ^ k' :=
        mul_le_mul hkQ hbk (by norm_num) (by positivity)
    _ = ((k' + 1 : ℕ) : ℝ) * b ^ k' * (a - b) := by
        rw [hab]
        ring
    _ ≤ _ := hinc

/-- Rewriting a negative power of a lower bound. -/
theorem rpow_neg_le_of_le {δ c e : ℝ} (hc : 0 < c) (hcδ : 1 / c ≤ δ) (he : 0 ≤ e) :
    δ ^ (-e) ≤ c ^ e := by
  have h1 : δ ^ (-e) ≤ (1 / c) ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hcδ (by linarith)
  rwa [one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv] at h1

/-- **Boppana's sparse thresholds.** For `1 ≤ h` and `2h ≤ Q + 1`, the threshold `[h ≤ |x|]` has
a formula with at most `C Q h^(γ-1) log²(2Q)` leaves. -/
theorem exists_lowRank : ∃ C : ℝ, 0 < C ∧ ∀ Q h : ℕ, 1 ≤ h → 2 * h ≤ Q + 1 →
    ∃ F : Formula (Fin Q), (∀ x, F.eval x = decide (h ≤ weight x)) ∧
      (F.leaves : ℝ) ≤ C * Q * (h : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨C₃, hC₃, hamp⟩ := amplify
  have hγ := Valiant.gamma_sub_two_pos
  refine ⟨max (14 * 21 ^ (γ - 2) * C₃) 3, by positivity, ?_⟩
  intro Q h hh1 hhQ
  have hQ1 : 1 ≤ Q := by omega
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hL : Real.log 2 ≤ Real.log (2 * Q) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hL0 : 0 < Real.log (2 * Q) := by linarith
  have hC1 : 3 ≤ max (14 * 21 ^ (γ - 2) * C₃) 3 := le_max_right _ _
  have hC2 : 14 * 21 ^ (γ - 2) * C₃ ≤ max (14 * 21 ^ (γ - 2) * C₃) 3 := le_max_left _ _
  rcases eq_or_lt_of_le hh1 with hh | hh2
  · -- `h = 1`: the OR of all inputs.
    subst hh
    refine ⟨bigOr (List.ofFn fun i : Fin Q => Formula.var i), eval_bigOr_vars, ?_⟩
    rw [leaves_bigOr_vars, Nat.cast_one, Real.one_rpow, mul_one]
    have h3 : (1 : ℝ) ≤ 3 * Real.log (2 * Q) ^ 2 := by nlinarith
    have h4 : (Q : ℝ) ≤ 3 * Q * Real.log (2 * Q) ^ 2 := by nlinarith
    have h5 : 3 * (Q : ℝ) * Real.log (2 * Q) ^ 2 ≤
        max (14 * 21 ^ (γ - 2) * C₃) 3 * Q * Real.log (2 * Q) ^ 2 := by gcongr
    linarith
  · -- `h ≥ 2`: sample, amplify, extend by monotonicity.
    have hh2' : 2 ≤ h := hh2
    set k := (Q + h - 1) / h with hk
    have hh0 : 0 < h := by omega
    have hkh2 : k * h ≤ Q + h - 1 := by
      rw [hk]
      exact Nat.div_mul_le_self _ _
    obtain ⟨R, hRl, hRp⟩ := exists_orSample (S := Fin Q) (by simp only [Fintype.card_fin]; omega)
      (fun p => Formula.var p) (fun _ => le_rfl) k
    have hprob : ∀ x, R.prob x = 1 - (1 - (weight x : ℝ) / Q) ^ k := fun x => by
      rw [hRp, weight_eq_sum_boolInd, Fintype.card_fin]
      rfl
    set Acc := Finset.univ.filter fun x : Fin Q → Bool => weight x = h
    set Rej := Finset.univ.filter fun x : Fin Q → Bool => weight x = h - 1
    set pp : ℝ := 1 - (1 - (h : ℝ) / Q) ^ k
    set pm : ℝ := 1 - (1 - ((h : ℝ) - 1) / Q) ^ k
    have hgap : 1 / (21 * (h : ℝ)) ≤ pp - pm := by
      have := boppana_gap hh2' hhQ
      rw [← hk] at this
      simp only [pp, pm]
      linarith
    have hgap0 : 0 < pp - pm := lt_of_lt_of_le (by positivity) hgap
    obtain ⟨F, hFA, hFR, hFl⟩ := hamp R k pm pp Acc Rej hRl (by linarith)
      (fun x hx => by
        have hx' : weight x = h := (Finset.mem_filter.mp hx).2
        rw [hprob, hx'])
      (fun x hx => by
        have hx' : weight x = h - 1 := (Finset.mem_filter.mp hx).2
        rw [hprob, hx', Nat.cast_sub hh1, Nat.cast_one])
    refine ⟨F, fun x => Global.eval_eq_decide_of_critical F hh1 (by omega)
      (fun p hp => hFA p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
      (fun p hp => hFR p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)) x, ?_⟩
    -- The size bound.
    have hN : Acc.card + Rej.card ≤ (2 * Q) ^ h := by
      have h1 : Acc.card ≤ Q ^ h := card_weight_eq_le Q h
      have h2 : Rej.card ≤ Q ^ (h - 1) := card_weight_eq_le Q (h - 1)
      have h3 : Q ^ (h - 1) ≤ Q ^ h := Nat.pow_le_pow_right hQ1 (by omega)
      have h4 : 2 * Q ^ h ≤ (2 * Q) ^ h := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh1)
      omega
    have hlog := one_add_log_sq_le (N := Acc.card + Rej.card) hQ1 hh1 hN
    push_cast at hlog
    have hδ : (pp - pm) ^ (-(γ - 2)) ≤ (21 * h) ^ (γ - 2) :=
      rpow_neg_le_of_le (by positivity) (by simpa using hgap) hγ.le
    have hk2 : (k : ℝ) * h ≤ 2 * Q := by
      have : k * h ≤ 2 * Q := by omega
      exact_mod_cast this
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh0
    have hrpow : (21 * (h : ℝ)) ^ (γ - 2) * h = 21 ^ (γ - 2) * (h : ℝ) ^ (γ - 1) := by
      rw [Real.mul_rpow (by norm_num) hh'.le, mul_assoc, ← Real.rpow_add_one hh'.ne']
      congr 2
      ring
    have hA : 0 ≤ (21 * (h : ℝ)) ^ (γ - 2) := by positivity
    calc (F.leaves : ℝ)
        ≤ C₃ * k * (pp - pm) ^ (-(γ - 2)) * (1 + Real.log (Acc.card + Rej.card)) ^ 2 := hFl
      _ ≤ C₃ * k * (21 * h) ^ (γ - 2) * (7 * (h : ℝ) ^ 2 * Real.log (2 * Q) ^ 2) := by
          gcongr
      _ = 7 * C₃ * ((k * h) * ((21 * (h : ℝ)) ^ (γ - 2) * h)) * Real.log (2 * Q) ^ 2 := by ring
      _ ≤ 7 * C₃ * ((2 * Q) * (21 ^ (γ - 2) * (h : ℝ) ^ (γ - 1))) * Real.log (2 * Q) ^ 2 := by
          rw [hrpow]
          gcongr
      _ = (14 * 21 ^ (γ - 2) * C₃) * Q * (h : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by ring
      _ ≤ max (14 * 21 ^ (γ - 2) * C₃) 3 * Q * (h : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
          gcongr

/-- **Lemma 4, edge ranks.** Every threshold `[θ ≤ |x|]` on `Q` bits has a formula with at most
`C Q h^(γ-1) log²(2Q)` leaves, where `h = min θ (Q + 1 - θ)` is its distance to the nearer end.
So the rank `h` from either end, `[|x| ≥ h]` or `[|x| ≥ Q + 1 - h]`, costs `O(Q h^(γ-1) log²(2Q))`.
The thresholds `0` and `θ > Q` have `h = 0` and are constants. -/
theorem exists_edgeRank : ∃ C : ℝ, 0 < C ∧ ∀ Q θ : ℕ, ∃ F : Formula (Fin Q),
    (∀ x, F.eval x = decide (θ ≤ weight x)) ∧
      (F.leaves : ℝ) ≤ C * Q * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨C, hC, hlow⟩ := exists_lowRank
  refine ⟨C, hC, fun Q θ => ?_⟩
  have hRHS : (0 : ℝ) ≤ C * Q * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
      Real.log (2 * Q) ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos θ with hθ | hθ0
  · subst hθ
    refine ⟨.const true, fun x => by simp, ?_⟩
    simp only [leaves, Nat.cast_zero]
    exact hRHS
  by_cases hθQ : Q < θ
  · refine ⟨.const false, fun x => ?_, ?_⟩
    · have := weight_le x
      simp only [eval]
      exact (decide_eq_false (by omega)).symm
    · simp only [leaves, Nat.cast_zero]
      exact hRHS
  have hθQ' : θ ≤ Q := not_lt.mp hθQ
  by_cases hlowθ : 2 * θ ≤ Q + 1
  · obtain ⟨F, hF, hFl⟩ := hlow Q θ hθ0 hlowθ
    have hmin : min θ (Q + 1 - θ) = θ := min_eq_left (by omega)
    exact ⟨F, hF, by rw [hmin]; exact hFl⟩
  · obtain ⟨F, hF, hFl⟩ := hlow Q (Q + 1 - θ) (by omega) (by omega)
    have hmin : min θ (Q + 1 - θ) = Q + 1 - θ := min_eq_right (by omega)
    refine ⟨F.dual, fun x => ?_, by rw [leaves_dual, hmin]; exact hFl⟩
    rw [eval_dual, hF]
    have hw := Global.weight_add_weight_not x
    by_cases h1 : θ ≤ weight x
    · rw [decide_eq_true h1, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false h1, decide_eq_true (by omega)]
      rfl

/-- **Lemma 4, any threshold.** Every threshold `[θ ≤ |x|]` on `Q` bits has a formula with at
most `C Q^γ` leaves. -/
theorem exists_threshold_le_pow : ∃ C : ℝ, 0 < C ∧ ∀ Q θ : ℕ, ∃ F : Formula (Fin Q),
    (∀ x, F.eval x = decide (θ ≤ weight x)) ∧ (F.leaves : ℝ) ≤ C * (Q : ℝ) ^ γ := by
  obtain ⟨C₃, hC₃, hamp⟩ := amplify
  have hγ := Valiant.gamma_sub_two_pos
  refine ⟨9 * C₃, by positivity, fun Q θ => ?_⟩
  have hRHS : (0 : ℝ) ≤ 9 * C₃ * (Q : ℝ) ^ γ := by positivity
  rcases Nat.eq_zero_or_pos θ with hθ | hθ0
  · subst hθ
    refine ⟨.const true, fun x => by simp, ?_⟩
    simp only [leaves, Nat.cast_zero]
    exact hRHS
  by_cases hθQ : Q < θ
  · refine ⟨.const false, fun x => ?_, ?_⟩
    · have := weight_le x
      simp only [eval]
      exact (decide_eq_false (by omega)).symm
    · simp only [leaves, Nat.cast_zero]
      exact hRHS
  have hθQ' : θ ≤ Q := not_lt.mp hθQ
  have hQ1 : 1 ≤ Q := by omega
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨R, hRl, hRp⟩ := exists_orSample (S := Fin Q) (by simp only [Fintype.card_fin]; omega)
    (fun p => Formula.var p) (fun _ => le_rfl) 1
  have hprob : ∀ x, R.prob x = (weight x : ℝ) / Q := fun x => by
    rw [hRp, weight_eq_sum_boolInd, Fintype.card_fin]
    simp
  set Acc := Finset.univ.filter fun x : Fin Q → Bool => weight x = θ
  set Rej := Finset.univ.filter fun x : Fin Q → Bool => weight x = θ - 1
  obtain ⟨F, hFA, hFR, hFl⟩ := hamp R 1 (((θ : ℝ) - 1) / Q) ((θ : ℝ) / Q) Acc Rej hRl
    (by rw [div_lt_div_iff_of_pos_right hQ0]; linarith)
    (fun x hx => by
      have hx' : weight x = θ := (Finset.mem_filter.mp hx).2
      rw [hprob, hx'])
    (fun x hx => by
      have hx' : weight x = θ - 1 := (Finset.mem_filter.mp hx).2
      rw [hprob, hx', Nat.cast_sub hθ0, Nat.cast_one])
  refine ⟨F, fun x => Global.eval_eq_decide_of_critical F hθ0 (by omega)
    (fun p hp => hFA p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    (fun p hp => hFR p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)) x, ?_⟩
  -- The size bound: `N ≤ 2^(Q+1)` boundary inputs and gap `1/Q`.
  have hN : ((Acc.card + Rej.card : ℕ) : ℝ) ≤ 2 ^ (Q + 1) := by
    have h1 : Acc.card ≤ 2 ^ Q := (Finset.card_le_univ _).trans (by simp)
    have h2 : Rej.card ≤ 2 ^ Q := (Finset.card_le_univ _).trans (by simp)
    have : Acc.card + Rej.card ≤ 2 ^ (Q + 1) := by rw [pow_succ]; omega
    exact_mod_cast this
  have hl2 := Real.log_two_lt_d9
  have hlogN : 1 + Real.log (Acc.card + Rej.card) ≤ 3 * Q := by
    have h0 : Real.log ((Acc.card + Rej.card : ℕ) : ℝ) ≤ (Q + 1) * Real.log 2 := by
      rcases Nat.eq_zero_or_pos (Acc.card + Rej.card) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        positivity
      · calc Real.log ((Acc.card + Rej.card : ℕ) : ℝ) ≤ Real.log (2 ^ (Q + 1)) :=
              Real.log_le_log (by exact_mod_cast h0) hN
          _ = (Q + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    push_cast at h0
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log (Acc.card + Rej.card) := by
    have := Real.log_natCast_nonneg (Acc.card + Rej.card)
    push_cast at this
    linarith
  have hδ : (((θ : ℝ) / Q) - ((θ : ℝ) - 1) / Q) ^ (-(γ - 2)) = (Q : ℝ) ^ (γ - 2) := by
    have : ((θ : ℝ) / Q) - ((θ : ℝ) - 1) / Q = (Q : ℝ)⁻¹ := by field_simp; ring
    rw [this, Real.inv_rpow hQ0.le, Real.rpow_neg (by positivity), inv_inv]
  have hpow : (Q : ℝ) ^ (γ - 2) * Q ^ 2 = Q ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hQ0]
    congr 1
    push_cast
    ring
  calc (F.leaves : ℝ)
      ≤ C₃ * ((1 : ℕ) : ℝ) * (((θ : ℝ) / Q) - ((θ : ℝ) - 1) / Q) ^ (-(γ - 2)) *
          (1 + Real.log (Acc.card + Rej.card)) ^ 2 := hFl
    _ ≤ C₃ * 1 * (Q : ℝ) ^ (γ - 2) * (3 * Q) ^ 2 := by
        rw [hδ, Nat.cast_one]
        gcongr
    _ = 9 * C₃ * ((Q : ℝ) ^ (γ - 2) * Q ^ 2) := by ring
    _ = 9 * C₃ * (Q : ℝ) ^ γ := by rw [hpow]

end ExplicitMajority
