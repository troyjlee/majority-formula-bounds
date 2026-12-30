import ExplicitMajority.Ranks.EdgeRank

/-!
# Lemma 4: signed ranks on two columns

Manuscript, Lemma 4 (Ranks near an end), signed thresholds. The inputs are two columns of `Q`
bits, the low column `x ∘ Sum.inl` and the high column `x ∘ Sum.inr`. Let `u` count the ones of
the low column and `w` the zeros of the high column. For `1 - K ≤ t ≤ K ≤ Q`, the signed rank
`[min(u, K) - min(w, K) ≥ t]` has a formula with `O(Q K^(γ-1) log²(2Q))` leaves
(`exists_signedRank`).

The proof follows the manuscript. For `1 ≤ t ≤ K`:
* `exists_signedCompare`: pad the low column with zeros and the high column with `t` zeros and
  then ones, to `m = 4(Q + K)` slots each. With equal probabilities take the OR of
  `k = ⌈m/K⌉` low samples or the AND of `k` high samples. The acceptance probability is
  `1/2 + (g(u) - g(w + t))/2` with `g(z) = 1 - (1 - z/m)^k`, so the cases `u ≥ w + t` and
  `u < w + t` are separated by at least `1/(42 K)` (`signed_gap`). Lemma 3 on the sparse inputs
  (`u ≤ K` and `w + t ≤ K`, at most `(2Q)^(2K+1)` of them) gives the comparison.
* `exists_signedRank_pos`: conjoin with the edge rank `[w ≤ K - t]` of the high column. Where
  `u > K` the comparison accepts by monotonicity, and where `w > K - t` the edge rank rejects.
For `1 - K ≤ t ≤ 0`, swap the columns and dualize: `F_t(u, w) = ¬F_(1-t)(w, u)`.
-/

namespace ExplicitMajority

open Formula RandFormula

/-- Low slots: the low column, followed by `P` constant zeros. -/
def lowSlot (Q P : ℕ) : Fin Q ⊕ Fin P → Formula (Fin Q ⊕ Fin Q) :=
  Sum.elim (fun j => .var (Sum.inl j)) fun _ => .const false

/-- High slots: the high column, followed by `t` constant zeros and `P` constant ones. -/
def highSlot (Q t P : ℕ) : Fin Q ⊕ (Fin t ⊕ Fin P) → Formula (Fin Q ⊕ Fin Q) :=
  Sum.elim (fun j => .var (Sum.inr j)) (Sum.elim (fun _ => .const false) fun _ => .const true)

theorem sum_lowSlot (Q P : ℕ) (x : Fin Q ⊕ Fin Q → Bool) :
    ∑ s, boolInd ((lowSlot Q P s).eval x) = weight (x ∘ Sum.inl) := by
  rw [Fintype.sum_sum_type, weight_eq_sum_boolInd]
  simp [lowSlot]

theorem sum_highSlot (Q t P : ℕ) (x : Fin Q ⊕ Fin Q → Bool) :
    ∑ s, boolInd ((highSlot Q t P s).eval x) =
      (Q : ℝ) - weight (fun j => !x (Sum.inr j)) + P := by
  have hw := Global.weight_add_weight_not (x ∘ Sum.inr)
  have hw' : (weight (x ∘ Sum.inr) : ℝ) + weight (fun j => !x (Sum.inr j)) = Q := by
    exact_mod_cast hw
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ j : Fin Q, boolInd ((highSlot Q t P (Sum.inl j)).eval x)) =
      weight (x ∘ Sum.inr) := by
    rw [weight_eq_sum_boolInd]
    simp [highSlot]
  rw [h1]
  simp only [highSlot, Sum.elim_inr, Sum.elim_inl, eval, boolInd_false, boolInd_true,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, zero_add]
  linarith

/-- The gap of the signed seed: for `u + 1 ≤ v ≤ K`, `8K ≤ m` and `k = ⌈m/K⌉`, the low OR accepts
`u` with probability at least `1/(21 K)` less than it accepts `v`. -/
theorem signed_gap {m K k u v : ℕ} (hK : 1 ≤ K) (hKm : 8 * K ≤ m) (hk1 : m ≤ k * K)
    (hk2 : (k - 1) * K ≤ m) (huv : u + 1 ≤ v) (hv : v ≤ K) :
    1 / (21 * (K : ℝ)) ≤ (1 - (u : ℝ) / m) ^ k - (1 - (v : ℝ) / m) ^ k := by
  have hm0 : 0 < m := by omega
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk1
      omega
    · exact h0
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hvm : (v : ℝ) ≤ m := by
    have : v ≤ m := by omega
    exact_mod_cast this
  have huv' : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
  set a : ℝ := 1 - (u : ℝ) / m with ha
  set b : ℝ := 1 - ((u : ℝ) + 1) / m with hb
  have hb0 : 0 ≤ b := by
    rw [hb, sub_nonneg, div_le_one hm]
    linarith
  have hab : a - b = 1 / m := by
    rw [ha, hb]
    field_simp
    ring
  have hba : b ≤ a := by
    have : (0 : ℝ) ≤ 1 / m := by positivity
    linarith
  have hinc := pow_sub_pow_ge hb0 hba k'
  have hy : ((u : ℝ) + 1) / m ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    have : (8 : ℝ) * K ≤ m := by exact_mod_cast hKm
    have : (v : ℝ) ≤ K := by exact_mod_cast hv
    linarith
  have hbk : 1 / 21 ≤ b ^ k' := by
    refine one_sub_pow_ge (by positivity) hy k' ?_
    rw [mul_div_assoc', div_le_one hm]
    have h1 : k' * K ≤ m := by
      have := hk2
      simp only [Nat.add_sub_cancel] at this
      exact this
    have h2 : ((k' * K : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    have h3 : (v : ℝ) ≤ K := by exact_mod_cast hv
    push_cast at h2
    nlinarith
  have hkm : 1 / (K : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have : ((m : ℕ) : ℝ) ≤ ((k' + 1) * K : ℕ) := by exact_mod_cast hk1
    push_cast at this ⊢
    linarith
  have hcv : 0 ≤ 1 - (v : ℝ) / m := by
    rw [sub_nonneg, div_le_one hm]
    exact hvm
  have hvb : 1 - (v : ℝ) / m ≤ b := by
    rw [hb]
    have : ((u : ℝ) + 1) / m ≤ v / m := div_le_div_of_nonneg_right huv' hm.le
    linarith
  have hv' : (1 - (v : ℝ) / m) ^ (k' + 1) ≤ b ^ (k' + 1) := pow_le_pow_left₀ hcv hvb _
  calc 1 / (21 * (K : ℝ)) = 1 / K * (1 / 21) := by ring
    _ ≤ ((k' + 1 : ℕ) : ℝ) / m * b ^ k' := mul_le_mul hkm hbk (by norm_num) (by positivity)
    _ = ((k' + 1 : ℕ) : ℝ) * b ^ k' * (a - b) := by
        rw [hab]
        ring
    _ ≤ a ^ (k' + 1) - b ^ (k' + 1) := hinc
    _ ≤ a ^ (k' + 1) - (1 - (v : ℝ) / m) ^ (k' + 1) := by linarith

/-- The sparse inputs of two columns: at most `K` low ones and at most `K` high zeros. There are
at most `(2Q)^(2K)` of them. -/
theorem card_sparse_le {Q : ℕ} (hQ : 1 ≤ Q) (K : ℕ) :
    (Finset.univ.filter fun x : Fin Q ⊕ Fin Q → Bool =>
      weight (x ∘ Sum.inl) ≤ K ∧ weight (fun j => !x (Sum.inr j)) ≤ K).card ≤ (2 * Q) ^ (2 * K) := by
  classical
  set A := Finset.univ.filter fun y : Fin Q → Bool => weight y ≤ K
  have hA := card_weight_le_le hQ K
  calc _ ≤ (A ×ˢ A).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x ∘ Sum.inl, fun j => !x (Sum.inr j)))
          (fun x hx => ?_) (fun x _ y _ hxy => ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_coe, Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact hx
        · simp only [Prod.mk.injEq] at hxy
          funext v
          rcases v with j | j
          · exact congrFun hxy.1 j
          · have := congrFun hxy.2 j
            simpa using this
    _ = A.card * A.card := Finset.card_product _ _
    _ ≤ (2 * Q) ^ K * (2 * Q) ^ K := Nat.mul_le_mul hA hA
    _ = (2 * Q) ^ (2 * K) := by
        rw [← pow_add]
        congr 1
        ring

/-- **The comparison** for `1 ≤ t ≤ K ≤ Q`: a formula that decides `w + t ≤ u` on the sparse
inputs `u ≤ K`, `w + t ≤ K`, with `O(Q K^(γ-1) log²(2Q))` leaves. -/
theorem exists_signedCompare : ∃ C : ℝ, 0 < C ∧ ∀ Q K t : ℕ, 1 ≤ t → t ≤ K → K ≤ Q →
    ∃ G : Formula (Fin Q ⊕ Fin Q),
      (∀ x, weight (x ∘ Sum.inl) ≤ K → weight (fun j => !x (Sum.inr j)) + t ≤ K →
        G.eval x = decide (weight (fun j => !x (Sum.inr j)) + t ≤ weight (x ∘ Sum.inl))) ∧
      (G.leaves : ℝ) ≤ C * Q * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨C₃, hC₃, hamp⟩ := amplify
  have hγ := Valiant.gamma_sub_two_pos
  refine ⟨567 * 42 ^ (γ - 2) * C₃, by positivity, ?_⟩
  intro Q K t ht1 htK hKQ
  have hK1 : 1 ≤ K := by omega
  have hQ1 : 1 ≤ Q := by omega
  set m := 4 * (Q + K) with hmdef
  set k := (m + K - 1) / K with hkdef
  have hK0 : 0 < K := by omega
  have hkK1 : m ≤ k * K := by
    have := Nat.lt_div_mul_add (a := m + K - 1) hK0
    rw [← hkdef] at this
    omega
  have hkK2 : k * K ≤ m + K - 1 := by
    rw [hkdef]
    exact Nat.div_mul_le_self _ _
  have hm : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  -- The two sampled seeds and their mixture.
  have hcardL : Fintype.card (Fin Q ⊕ Fin (m - Q)) = m := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hcardH : Fintype.card (Fin Q ⊕ (Fin t ⊕ Fin (m - Q - t))) = m := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨RL, hRLl, hRLp⟩ := exists_orSample (by omega) (lowSlot Q (m - Q))
    (fun s => by rcases s with j | j <;> simp [lowSlot]) k
  obtain ⟨RH, hRHl, hRHp⟩ := exists_andSample (by omega) (highSlot Q t (m - Q - t))
    (fun s => by rcases s with j | j | j <;> simp [highSlot]) k
  set R := RL.mix2 RH (1 / 2) (by norm_num) (by norm_num)
  have hPH : (((m - Q - t : ℕ)) : ℝ) = m - Q - t := by
    have : m - Q - t + Q + t = m := by omega
    have h' : (((m - Q - t : ℕ)) : ℝ) + Q + t = m := by exact_mod_cast this
    linarith
  have hprob : ∀ x, R.prob x = 1 / 2 * (1 - (1 - (weight (x ∘ Sum.inl) : ℝ) / m) ^ k) +
      1 / 2 * (1 - ((weight (fun j => !x (Sum.inr j)) : ℝ) + t) / m) ^ k := by
    intro x
    rw [prob_mix2, hRLp, hRHp, sum_lowSlot, sum_highSlot, hcardL, hcardH, hPH]
    congr 2
    · norm_num
    · field_simp
      ring
  -- The sparse inputs on either side of the comparison.
  set Acc := Finset.univ.filter fun x : Fin Q ⊕ Fin Q → Bool =>
    weight (x ∘ Sum.inl) ≤ K ∧ weight (fun j => !x (Sum.inr j)) + t ≤ K ∧
      weight (fun j => !x (Sum.inr j)) + t ≤ weight (x ∘ Sum.inl)
  set Rej := Finset.univ.filter fun x : Fin Q ⊕ Fin Q → Bool =>
    weight (x ∘ Sum.inl) ≤ K ∧ weight (fun j => !x (Sum.inr j)) + t ≤ K ∧
      weight (x ∘ Sum.inl) < weight (fun j => !x (Sum.inr j)) + t
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  obtain ⟨G, hGA, hGR, hGl⟩ := hamp R k (1 / 2 - 1 / (42 * K)) (1 / 2) Acc Rej
    (leaves_mix2 hRLl hRHl _ _ _)
    (by have h42 : 0 < 1 / (42 * (K : ℝ)) := (by positivity); linarith)
    (fun x hx => by
      obtain ⟨hu, -, hwu⟩ := (Finset.mem_filter.mp hx).2
      rw [hprob]
      have hum : (weight (x ∘ Sum.inl) : ℝ) ≤ m := by
        have : weight (x ∘ Sum.inl) ≤ m := by omega
        exact_mod_cast this
      have hwu' : (weight (fun j => !x (Sum.inr j)) : ℝ) + t ≤ weight (x ∘ Sum.inl) := by
        exact_mod_cast hwu
      have h0 : 0 ≤ 1 - (weight (x ∘ Sum.inl) : ℝ) / m := by
        rw [sub_nonneg, div_le_one hm]
        exact hum
      have h1 : 1 - (weight (x ∘ Sum.inl) : ℝ) / m ≤
          1 - ((weight (fun j => !x (Sum.inr j)) : ℝ) + t) / m := by
        have := div_le_div_of_nonneg_right hwu' hm.le
        linarith
      have := pow_le_pow_left₀ h0 h1 k
      linarith)
    (fun x hx => by
      obtain ⟨hu, hw, hlt⟩ := (Finset.mem_filter.mp hx).2
      rw [hprob]
      have hg := signed_gap (m := m) (k := k) (u := weight (x ∘ Sum.inl))
        (v := weight (fun j => !x (Sum.inr j)) + t) hK1 (by omega) hkK1 (by
          have : (k - 1) * K = k * K - K := Nat.sub_one_mul k K
          omega) (by omega) hw
      push_cast at hg
      have : 1 / (21 * (K : ℝ)) = 2 * (1 / (42 * K)) := by field_simp; ring
      linarith)
  refine ⟨G, fun x hu hw => ?_, ?_⟩
  · by_cases hwu : weight (fun j => !x (Sum.inr j)) + t ≤ weight (x ∘ Sum.inl)
    · rw [decide_eq_true hwu]
      exact hGA x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hw, hwu⟩)
    · rw [decide_eq_false hwu]
      exact hGR x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hw, by omega⟩)
  -- The size bound.
  have hsparse := card_sparse_le hQ1 K
  have hN : Acc.card + Rej.card ≤ (2 * Q) ^ (2 * K + 1) := by
    have h1 : Acc.card ≤ (2 * Q) ^ (2 * K) := le_trans (Finset.card_le_card fun x hx => by
      simp only [Acc, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by omega⟩) hsparse
    have h2 : Rej.card ≤ (2 * Q) ^ (2 * K) := le_trans (Finset.card_le_card fun x hx => by
      simp only [Rej, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by omega⟩) hsparse
    rw [pow_succ]
    have : 2 ≤ 2 * Q := by omega
    nlinarith
  have hlog := one_add_log_sq_le (N := Acc.card + Rej.card) hQ1 (by omega : 1 ≤ 2 * K + 1) hN
  push_cast at hlog
  have hlog' : (1 + Real.log (Acc.card + Rej.card)) ^ 2 ≤
      63 * (K : ℝ) ^ 2 * Real.log (2 * Q) ^ 2 := by
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have : (2 * (K : ℝ) + 1) ^ 2 ≤ 9 * (K : ℝ) ^ 2 := by nlinarith
    have hL : 0 ≤ Real.log (2 * Q) ^ 2 := sq_nonneg _
    nlinarith
  have hδ : (1 / 2 - (1 / 2 - 1 / (42 * (K : ℝ)))) ^ (-(γ - 2)) ≤ (42 * K) ^ (γ - 2) :=
    rpow_neg_le_of_le (by positivity) (by ring_nf; rfl) hγ.le
  have hk9 : (k : ℝ) * K ≤ 9 * Q := by
    have : k * K ≤ 9 * Q := by omega
    exact_mod_cast this
  have hrpow : (42 * (K : ℝ)) ^ (γ - 2) * K = 42 ^ (γ - 2) * (K : ℝ) ^ (γ - 1) := by
    rw [Real.mul_rpow (by norm_num) hK'.le, mul_assoc, ← Real.rpow_add_one hK'.ne']
    congr 2
    ring
  have hA : 0 ≤ (42 * (K : ℝ)) ^ (γ - 2) := by positivity
  calc (G.leaves : ℝ)
      ≤ C₃ * k * (1 / 2 - (1 / 2 - 1 / (42 * (K : ℝ)))) ^ (-(γ - 2)) *
          (1 + Real.log (Acc.card + Rej.card)) ^ 2 := hGl
    _ ≤ C₃ * k * (42 * K) ^ (γ - 2) * (63 * (K : ℝ) ^ 2 * Real.log (2 * Q) ^ 2) := by
        gcongr
    _ = 63 * C₃ * ((k * K) * ((42 * (K : ℝ)) ^ (γ - 2) * K)) * Real.log (2 * Q) ^ 2 := by ring
    _ ≤ 63 * C₃ * ((9 * Q) * (42 ^ (γ - 2) * (K : ℝ) ^ (γ - 1))) * Real.log (2 * Q) ^ 2 := by
        rw [hrpow]
        gcongr
    _ = (567 * 42 ^ (γ - 2) * C₃) * Q * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by ring

/-- **Signed ranks for `1 ≤ t ≤ K`.** -/
theorem exists_signedRank_pos : ∃ C : ℝ, 0 < C ∧ ∀ Q K t : ℕ, 1 ≤ t → t ≤ K → K ≤ Q →
    ∃ F : Formula (Fin Q ⊕ Fin Q), (∀ x, F.eval x = decide ((t : ℤ) ≤
        (min (weight (x ∘ Sum.inl)) K : ℤ) - (min (weight fun j => !x (Sum.inr j)) K : ℤ))) ∧
      (F.leaves : ℝ) ≤ C * Q * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨CG, hCG, hcmp⟩ := exists_signedCompare
  obtain ⟨CE, hCE, hedge⟩ := exists_edgeRank
  have hγ := Valiant.gamma_sub_two_pos
  refine ⟨CG + CE, by positivity, fun Q K t ht1 htK hKQ => ?_⟩
  obtain ⟨G, hG, hGl⟩ := hcmp Q K t ht1 htK hKQ
  obtain ⟨E, hE, hEl⟩ := hedge Q (Q - K + t)
  refine ⟨.and G (E.rename Sum.inr), fun x => ?_, ?_⟩
  · have hwQ := Global.weight_add_weight_not (x ∘ Sum.inr)
    have hu : weight (x ∘ Sum.inl) ≤ Q := weight_le _
    have hH : (E.rename Sum.inr).eval x =
        decide (weight (fun j => !x (Sum.inr j)) + t ≤ K) := by
      rw [eval_rename, hE]
      exact decide_eq_decide.mpr (by simp only [Function.comp_def] at hwQ ⊢; omega)
    simp only [eval]
    rw [hH]
    by_cases hw : weight (fun j => !x (Sum.inr j)) + t ≤ K
    · rw [decide_eq_true hw, Bool.and_true]
      by_cases hu' : weight (x ∘ Sum.inl) ≤ K
      · rw [hG x hu' hw]
        exact decide_eq_decide.mpr (by omega)
      · rw [decide_eq_true (by omega)]
        obtain ⟨y', hy'le, hy'w⟩ :=
          Global.exists_le_of_le_weight (x ∘ Sum.inl) (C := K) (by omega)
        have hx'le : ∀ v, Sum.elim y' (x ∘ Sum.inr) v = true → x v = true := by
          rintro (j | j) h
          · exact hy'le j h
          · exact h
        have h1 : weight (Sum.elim y' (x ∘ Sum.inr) ∘ Sum.inl) = K := by
          rw [Sum.elim_comp_inl]
          exact hy'w
        have h2 : weight (fun j => !(Sum.elim y' (x ∘ Sum.inr)) (Sum.inr j)) =
            weight (fun j => !x (Sum.inr j)) := rfl
        have := hG (Sum.elim y' (x ∘ Sum.inr)) (by omega) (by omega)
        rw [h1, h2, decide_eq_true (by omega)] at this
        exact eval_mono hx'le G this
    · rw [decide_eq_false hw, Bool.and_false]
      exact (decide_eq_false (by omega)).symm
  · have hmin : ((min (Q - K + t) (Q + 1 - (Q - K + t)) : ℕ) : ℝ) ≤ K := by
      have : min (Q - K + t) (Q + 1 - (Q - K + t)) ≤ K := by omega
      exact_mod_cast this
    have hpow : ((min (Q - K + t) (Q + 1 - (Q - K + t)) : ℕ) : ℝ) ^ (γ - 1) ≤ (K : ℝ) ^ (γ - 1) :=
      Real.rpow_le_rpow (by positivity) hmin (by linarith)
    have hEl' : (E.leaves : ℝ) ≤ CE * Q * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
      refine hEl.trans ?_
      gcongr
    simp only [leaves, leaves_rename]
    push_cast
    linarith

/-- **Lemma 4, signed ranks.** For two columns of `Q` bits, with `u` ones in the low column
`x ∘ Sum.inl` and `w` zeros in the high column `x ∘ Sum.inr`, every signed rank
`[t ≤ min(u, K) - min(w, K)]` with `1 - K ≤ t ≤ K ≤ Q` has a formula with at most
`C Q K^(γ-1) log²(2Q)` leaves. -/
theorem exists_signedRank : ∃ C : ℝ, 0 < C ∧ ∀ (Q K : ℕ) (t : ℤ), K ≤ Q → 1 - (K : ℤ) ≤ t →
    t ≤ K → ∃ F : Formula (Fin Q ⊕ Fin Q), (∀ x : Fin Q ⊕ Fin Q → Bool,
      F.eval x = decide (t ≤
        (min (weight (x ∘ Sum.inl)) K : ℤ) - (min (weight fun j => !x (Sum.inr j)) K : ℤ))) ∧
      (F.leaves : ℝ) ≤ C * Q * (K : ℝ) ^ (γ - 1) * Real.log (2 * Q) ^ 2 := by
  obtain ⟨C, hC, hpos⟩ := exists_signedRank_pos
  refine ⟨C, hC, fun Q K t hKQ ht1 ht2 => ?_⟩
  rcases lt_or_ge 0 t with ht0 | ht0
  · obtain ⟨tn, rfl⟩ : ∃ tn : ℕ, t = tn := ⟨t.toNat, (Int.toNat_of_nonneg ht0.le).symm⟩
    exact hpos Q K tn (by omega) (by omega) hKQ
  · obtain ⟨tn, htn⟩ : ∃ tn : ℕ, (tn : ℤ) = 1 - t :=
      ⟨(1 - t).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨G, hG, hGl⟩ := hpos Q K tn (by omega) (by omega) hKQ
    refine ⟨(G.rename Sum.swap).dual, fun x => ?_, by rw [leaves_dual, leaves_rename]; exact hGl⟩
    rw [eval_dual, eval_rename, hG]
    have h1 : weight ((fun i => !x (Sum.swap i)) ∘ Sum.inl) = weight fun j => !x (Sum.inr j) :=
      rfl
    have h2 : weight (fun j => !(fun i => !x (Sum.swap i)) (Sum.inr j)) =
        weight (x ∘ Sum.inl) := by
      simp only [Sum.swap_inr, Bool.not_not]
      rfl
    rw [h1, h2]
    by_cases h : t ≤ (min (weight (x ∘ Sum.inl)) K : ℤ) - (min (weight fun j => !x (Sum.inr j)) K : ℤ)
    · rw [decide_eq_true h, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]
      rfl

end ExplicitMajority
