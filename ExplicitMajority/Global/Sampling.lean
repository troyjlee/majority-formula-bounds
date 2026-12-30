import ExplicitMajority.Global.GapGate
import ExplicitMajority.Global.Readout
import ExplicitMajority.Mixer.Block

/-!
# Sampling a density gap using the walk permutations

Use the same deviation estimate on the counts of ones or zeros, according to
which answer is promised. The outputs retained may be any initial segment.
All estimates refer to a fixed set of matchings, independent of the input.
-/

namespace ExplicitMajority.Global.Reader

open Finset Mixer Formula

abbrev Graph (n : ℕ) := Fin 3 → Equiv.Perm (Fin n)

variable {n r : ℕ}

def sample (σ : Graph n) (h : ℕ) (i : Fin n) (a : Fin (2 ^ h)) : Fin n :=
  rowPerm σ h a.val i

def layer (σ : Graph n) (h : ℕ) (g : Formula (Fin (2 ^ h))) (hr : r ≤ n)
    (i : Fin r) : Formula (Fin n) :=
  g.rename (sample σ h (Fin.castLE hr i))

@[simp] theorem leaves_layer (σ : Graph n) (h : ℕ) (g : Formula (Fin (2 ^ h))) (hr : r ≤ n)
    (i : Fin r) : (layer σ h g hr i).leaves = g.leaves := leaves_rename _ _

/-- Sum of squared deviations of the unnormalized neighborhood counts. -/
theorem sample_variance {σ : Graph n} (hs : Spectral σ) (h : ℕ) (b : Bool)
    (x : Fin n → Bool) (hn : 0 < n) :
    ∑ i, ((wrong b (x ∘ sample σ h i) : ℝ) - 2^h * ((wrong b x : ℝ) / n)) ^ 2 ≤
      36 * ((h : ℝ) + 1)^2 * 2^h * n := by
  let p := (wrong b x : ℝ) / n
  let f := fun i => boolInd (x i != b) - p
  have hn' : 0 < (n : ℝ) := by positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast weight_le (fun i => x i != b))
  have hf : ∑ i, f i = 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, ← weight_eq_sum_boolInd]
    change (wrong b x : ℝ) - (n : ℝ) * ((wrong b x : ℝ) / n) = 0
    field_simp
    ring
  have hv : ∑ i, f i ^ 2 ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        unfold f
        have h₀ := boolInd_nonneg (x i != b)
        have h₁ := boolInd_le_one (x i != b)
        nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hp, mul_nonneg (sub_nonneg.mpr hp') h₀]
      _ = _ := by simp
  have he (i : Fin n) :
      (wrong b (x ∘ sample σ h i) : ℝ) - 2^h * p =
        ∑ a ∈ range (2^h), f (rowPerm σ h (0 * 2^h + a) i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => f (rowPerm σ h (0 * 2^h + a) i))]
    simp only [wrong, weight_eq_sum_boolInd, Function.comp_apply, sample, f,
      Nat.zero_mul, Nat.zero_add, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans _ ((walk_block_inv σ hs (le_refl h) 0 f hf).trans
    (mul_le_mul_of_nonneg_left hv (by positivity)))
  exact le_of_eq (sum_congr rfl fun i _ => congrArg (· ^ 2) (he i))

/-- Each incorrect retained output contributes at least the squared gap to the
variance. A sampling degree satisfying the last inequality leaves ≤ r/4 errors. -/
theorem layer_correct {σ : Graph n} (hs : Spectral σ) (h : ℕ)
    (g : Formula (Fin (2 ^ h))) {p gap : ℝ} (hg : 0 < gap)
    (good : ∀ b : Bool, ∀ y, (wrong b y : ℝ) < (p + gap) * (2:ℝ)^h → g.eval y = b)
    (hn : 0 < n) (hr : r ≤ n) (b : Bool) (x : Fin n → Bool)
    (hx : (wrong b x : ℝ) ≤ p * n)
    (degree : 4 * (36 * ((h : ℝ) + 1)^2) * n ≤ (r : ℝ) * 2^h * gap^2) :
    4 * wrong b (fun i => (layer σ h g hr i).eval x) ≤ r := by
  let y := fun i => (layer σ h g hr i).eval x
  let q := (2 : ℝ)^h
  let dev := fun i => (wrong b (x ∘ sample σ h i) : ℝ) - q * ((wrong b x : ℝ) / n)
  have hq : 0 < q := by unfold q; positivity
  have hp := (div_le_iff₀ (show 0 < (n : ℝ) by positivity)).mpr hx
  have e : (wrong b y : ℝ) * (q * gap)^2 ≤ ∑ i, (dev i)^2 := by
    rw [wrong, weight_eq_sum_boolInd, sum_mul, sum_split_castLE hr (fun i => (dev i)^2)]
    apply le_add_of_le_of_nonneg _ (sum_nonneg (by intros; split <;> positivity))
    apply sum_le_sum
    intro i _
    by_cases hi : y i = b
    · simp [hi, sq_nonneg]
    have ht : (p + gap) * q ≤ (wrong b (x ∘ sample σ h (Fin.castLE hr i)) : ℝ) := by
      apply le_of_not_gt
      intro hlt
      apply hi
      rw [show y i = g.eval (x ∘ sample σ h (Fin.castLE hr i)) by exact eval_rename x _ _]
      exact good _ _ hlt
    have hl : q * gap ≤ dev (Fin.castLE hr i) := by
      unfold dev
      linarith [mul_le_mul_of_nonneg_left hp hq.le]
    have hbit : (y i != b) = true := by simpa using hi
    rw [hbit, boolInd_true, one_mul]
    exact pow_le_pow_left₀ (by positivity) hl _
  have htotal : (wrong b y : ℝ) * (q * gap)^2 ≤ 36 * ((h : ℝ) + 1)^2 * q * n :=
    e.trans (sample_variance hs h b x hn)
  have hfinal : (4 : ℝ) * wrong b y ≤ r := by
    apply le_of_mul_le_mul_right _ (show 0 < (q * gap)^2 by positivity)
    change 4 * (36 * ((h : ℝ) + 1)^2) * n ≤ (r : ℝ) * q * gap^2 at degree
    linarith [mul_le_mul_of_nonneg_right degree hq.le]
  exact_mod_cast hfinal

end ExplicitMajority.Global.Reader
