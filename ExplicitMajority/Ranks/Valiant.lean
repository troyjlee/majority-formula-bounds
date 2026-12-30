import ExplicitMajority.Ranks.Random
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Valiant's amplification

Manuscript, Lemma 3 (Amplification, Valiant). Suppose a random formula with at most `s` leaves
accepts every input that should be rejected with probability at most `p₋` and every input that
should be accepted with probability at least `p₊`, with gap `δ = p₊ - p₋ > 0`. For every set of
`N` inputs, some fixed formula is correct on all of them and has
`O(s δ^(-(γ-2)) (1 + log N)²)` leaves (`amplify`). Here `γ = 2 + log 2 / log (√5 - 1)` is
Valiant's exponent, and `κ = (√5 - 1)²` satisfies `κ^(γ-2) = 4`.

The proof follows the manuscript. Mix the seed with constants so that the two endpoints become
`p∘ ± δ/8`, where `p∘ = (3 - √5)/2` is the interior fixed point of `valiantMap`, and apply
Valiant's step `(F₁ ∨ F₂) ∧ (F₃ ∨ F₄)` repeatedly.
1. *Near the fixed point* (`phaseA`): a step multiplies the distance `d` from `p∘` by about `κ`,
   precisely `d' ≥ κ d (1 - 5d/2)` (`vm_upper_ge`, `vm_lower_ge`). The potential
   `ψ(d) = d + 10 d²` then grows by the factor `κ` exactly while `d ≤ 1/40`. So
   `log_κ (1/δ) + O(1)` steps reach distance `1/40`, using `4^(log_κ (1/δ)) = δ^(-(γ-2))`
   seeds. This replaces the manuscript's bounded product of distortion factors.
2. *A fixed number of steps* (`phaseB`) brings the errors below `1/8`.
3. *Squaring* (`iterate_le_sq`): each further step takes an error `ε` to at most `4ε²`, so
   `O(log log N)` steps, that is `O((1 + log N)²)` seeds, make the error below `1/(4N)`.
The union bound (`RandFormula.exists_correct`) then gives the formula.

`levels` counts the steps. The constant is absolute; it is not optimized.
-/

namespace ExplicitMajority

/-- Valiant's exponent `γ = 2 + log 2 / log (√5 - 1) = 5.2705…` (manuscript, Section 1). -/
scoped notation "γ" => (2 + Real.log 2 / Real.log (Real.sqrt 5 - 1) : ℝ)

namespace Valiant

/-! ### The map on `[0, 1]` -/

theorem vm_nonneg (p : ℝ) : 0 ≤ valiantMap p := sq_nonneg _

theorem vm_mono {p p' : ℝ} (h0 : 0 ≤ p) (h : p ≤ p') (h1 : p' ≤ 1) :
    valiantMap p ≤ valiantMap p' := by
  unfold valiantMap
  have a : (1 - p') ^ 2 ≤ (1 - p) ^ 2 := by nlinarith
  have b : 0 ≤ 1 - (1 - p) ^ 2 := by nlinarith
  exact pow_le_pow_left₀ b (by linarith) 2

theorem vm_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : valiantMap p ≤ 1 := by
  have := vm_mono h0 h1 le_rfl
  simpa [valiantMap] using this

theorem iterate_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    0 ≤ valiantMap^[n] p ∧ valiantMap^[n] p ≤ 1 := by
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨vm_nonneg _, vm_le_one ih.1 ih.2⟩

theorem iterate_mono {p p' : ℝ} (h0 : 0 ≤ p) (h : p ≤ p') (h1 : p' ≤ 1) (n : ℕ) :
    valiantMap^[n] p ≤ valiantMap^[n] p' := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact vm_mono (iterate_mem h0 (h.trans h1) n).1 ih (iterate_mem (h0.trans h) h1 n).2

/-! ### Squaring the errors -/

theorem vm_le_sq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : valiantMap p ≤ 4 * p ^ 2 := by
  unfold valiantMap
  have : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  rw [this, mul_pow]
  have : (2 - p) ^ 2 ≤ 4 := by nlinarith
  nlinarith [sq_nonneg p]

theorem one_sub_vm_le_sq (p : ℝ) : 1 - valiantMap p ≤ 4 * (1 - p) ^ 2 := by
  unfold valiantMap
  nlinarith [sq_nonneg (1 - p), pow_le_pow_left₀ (sq_nonneg (1 - p)) (le_refl ((1 - p) ^ 2)) 2]

/-- Each step at most squares four times the rejection error. -/
theorem iterate_le_sq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) :
    4 * valiantMap^[k] p ≤ (4 * p) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hm := iterate_mem h0 h1 k
    have := vm_le_sq hm.1 hm.2
    have h4 : 0 ≤ 4 * valiantMap^[k] p := by linarith [hm.1]
    calc 4 * valiantMap (valiantMap^[k] p) ≤ (4 * valiantMap^[k] p) ^ 2 := by nlinarith
      _ ≤ ((4 * p) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ h4 ih 2

/-- Each step at most squares four times the acceptance error. -/
theorem one_sub_iterate_le_sq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) :
    4 * (1 - valiantMap^[k] p) ≤ (4 * (1 - p)) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hm := iterate_mem h0 h1 k
    have := one_sub_vm_le_sq (valiantMap^[k] p)
    have h4 : 0 ≤ 4 * (1 - valiantMap^[k] p) := by linarith [hm.2]
    calc 4 * (1 - valiantMap (valiantMap^[k] p)) ≤ (4 * (1 - valiantMap^[k] p)) ^ 2 := by
          nlinarith
      _ ≤ ((4 * (1 - p)) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ h4 ih 2

/-! ### Near the fixed point

`q = (√5 - 1)/2` satisfies `q² + q = 1`. The fixed point is `p∘ = 1 - q = q²` and the slope there
is `κ = 4 q² = (√5 - 1)²`. -/

section FixedPoint

variable {q : ℝ}

theorem q_gt (hq : q ^ 2 + q = 1) (hq0 : 0 < q) : 0.618 < q := by nlinarith

theorem q_lt (hq : q ^ 2 + q = 1) (hq0 : 0 < q) : q < 0.6181 := by nlinarith

/-- The map around its fixed point, above it. -/
theorem vm_upper (hq : q ^ 2 + q = 1) (x : ℝ) :
    valiantMap (1 - q + x) =
      (1 - q) + x * (4 * q ^ 2 + (4 * q ^ 2 - 2 * q) * x - 4 * q * x ^ 2 + x ^ 3) := by
  unfold valiantMap
  linear_combination (1 - 2 * (q + 2 * q * x - x ^ 2) + (q ^ 2 + q - 1)) * hq

/-- The map around its fixed point, below it. -/
theorem vm_lower (hq : q ^ 2 + q = 1) (y : ℝ) :
    valiantMap (1 - q - y) =
      (1 - q) - y * (4 * q ^ 2 - (4 * q ^ 2 - 2 * q) * y - 4 * q * y ^ 2 - y ^ 3) := by
  unfold valiantMap
  linear_combination (1 - 2 * (q - 2 * q * y - y ^ 2) + (q ^ 2 + q - 1)) * hq

theorem vm_fixed (hq : q ^ 2 + q = 1) : valiantMap (1 - q) = 1 - q := by
  simpa using vm_upper hq 0

/-- Above the fixed point, a step multiplies the distance by at least `κ (1 - 5d/2)`. -/
theorem vm_upper_ge (hq : q ^ 2 + q = 1) (hq0 : 0 < q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 40) : 4 * q ^ 2 * x * (1 - 5 / 2 * x) ≤ valiantMap (1 - q + x) - (1 - q) := by
  rw [vm_upper hq]
  have h1 := q_gt hq hq0
  have h2 := q_lt hq hq0
  have key : 0 ≤ (14 * q ^ 2 - 2 * q) - 4 * q * x + x ^ 2 := by nlinarith
  have : x * (4 * q ^ 2 + (4 * q ^ 2 - 2 * q) * x - 4 * q * x ^ 2 + x ^ 3) -
      4 * q ^ 2 * x * (1 - 5 / 2 * x) = x ^ 2 * ((14 * q ^ 2 - 2 * q) - 4 * q * x + x ^ 2) := by
    ring
  nlinarith [mul_nonneg (sq_nonneg x) key]

/-- Below the fixed point, a step multiplies the distance by at least `κ (1 - 5d/2)`. -/
theorem vm_lower_ge (hq : q ^ 2 + q = 1) (hq0 : 0 < q) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 40) : 4 * q ^ 2 * y * (1 - 5 / 2 * y) ≤ (1 - q) - valiantMap (1 - q - y) := by
  rw [vm_lower hq]
  have h1 := q_gt hq hq0
  have h2 := q_lt hq hq0
  have key : 0 ≤ 6 * q ^ 2 + 2 * q - 4 * q * y - y ^ 2 := by nlinarith
  have : (1 - q) - ((1 - q) - y * (4 * q ^ 2 - (4 * q ^ 2 - 2 * q) * y - 4 * q * y ^ 2 - y ^ 3)) -
      4 * q ^ 2 * y * (1 - 5 / 2 * y) = y ^ 2 * (6 * q ^ 2 + 2 * q - 4 * q * y - y ^ 2) := by
    ring
  nlinarith [mul_nonneg (sq_nonneg y) key]

/-- Above the fixed point, up to distance `1/2`, a step multiplies the distance by at least
`23/20`. -/
theorem vm_upper_grow (hq : q ^ 2 + q = 1) (hq0 : 0 < q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 2) : 23 / 20 * x ≤ valiantMap (1 - q + x) - (1 - q) := by
  rw [vm_upper hq]
  have h1 := q_gt hq hq0
  have h2 := q_lt hq hq0
  have hA : 0 ≤ x * ((1 / 2 - x) * (4 * q - 1 / 2 - x)) :=
    mul_nonneg hx0 (mul_nonneg (by linarith) (by linarith))
  have hB : 0 ≤ (1 / 2 - x) * (-(4 * q ^ 2 - 4 * q + 1 / 4)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : 0 ≤ 4 * q ^ 2 - 23 / 20 + (4 * q ^ 2 - 2 * q) * x - 4 * q * x ^ 2 + x ^ 3 := by
    nlinarith
  have : x * (4 * q ^ 2 + (4 * q ^ 2 - 2 * q) * x - 4 * q * x ^ 2 + x ^ 3) - 23 / 20 * x =
      x * (4 * q ^ 2 - 23 / 20 + (4 * q ^ 2 - 2 * q) * x - 4 * q * x ^ 2 + x ^ 3) := by ring
  nlinarith [mul_nonneg hx0 key]

/-- Below the fixed point, up to distance `13/50`, a step multiplies the distance by at least
`6/5`. -/
theorem vm_lower_grow (hq : q ^ 2 + q = 1) (hq0 : 0 < q) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 13 / 50) : 6 / 5 * y ≤ (1 - q) - valiantMap (1 - q - y) := by
  rw [vm_lower hq]
  have h1 := q_gt hq hq0
  have h2 := q_lt hq hq0
  have hy2 : y ^ 2 ≤ 13 / 50 * y := by nlinarith
  have hy3 : y ^ 3 ≤ (13 / 50) ^ 2 * y := by nlinarith
  have key : 0 ≤ 4 * q ^ 2 - 6 / 5 - (4 * q ^ 2 - 2 * q) * y - 4 * q * y ^ 2 - y ^ 3 := by
    nlinarith
  have : (1 - q) - ((1 - q) - y * (4 * q ^ 2 - (4 * q ^ 2 - 2 * q) * y - 4 * q * y ^ 2 - y ^ 3)) -
      6 / 5 * y = y * (4 * q ^ 2 - 6 / 5 - (4 * q ^ 2 - 2 * q) * y - 4 * q * y ^ 2 - y ^ 3) := by
    ring
  nlinarith [mul_nonneg hy0 key]

end FixedPoint

/-! ### Two generic iteration lemmas -/

/-- **Phase 1.** If a map `φ` of the distances satisfies `φ d ≥ κ d (1 - 5d/2)` for `d ≤ 1/40`,
with `κ ≥ 3/2`, then the potential `d + 10 d²` grows by the factor `κ` at every step until the
distance reaches `1/40`. So `n` steps reach `1/40` once `κ^n η > 1/32`. -/
theorem phaseA (φ : ℝ → ℝ) (κ D : ℝ) (hκ : 3 / 2 ≤ κ)
    (hmaps : ∀ d, 0 ≤ d → d ≤ D → 0 ≤ φ d ∧ φ d ≤ D)
    (hmono : ∀ d d', 0 ≤ d → d ≤ d' → d' ≤ D → φ d ≤ φ d')
    (hstep : ∀ d, 0 ≤ d → d ≤ 1 / 40 → κ * d * (1 - 5 / 2 * d) ≤ φ d)
    {η : ℝ} (hη0 : 0 ≤ η) (hηD : η ≤ D) {n : ℕ} (hn : 1 / 32 < κ ^ n * η) :
    1 / 40 ≤ φ^[n] η := by
  have claim : ∀ m : ℕ, (0 ≤ φ^[m] η ∧ φ^[m] η ≤ D) ∧
      (1 / 40 ≤ φ^[m] η ∨ κ ^ m * (η + 10 * η ^ 2) ≤ φ^[m] η + 10 * (φ^[m] η) ^ 2) := by
    intro m
    induction m with
    | zero => exact ⟨⟨hη0, hηD⟩, Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨⟨h0, hD'⟩, hor⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨hmaps _ h0 hD', ?_⟩
      by_cases hd40 : 1 / 40 ≤ φ^[m] η
      · left
        have h1 := hmono (1 / 40) _ (by norm_num) hd40 hD'
        have h2 := hstep (1 / 40) (by norm_num) le_rfl
        nlinarith
      · have hd40' : φ^[m] η < 1 / 40 := not_le.mp hd40
        rcases hor with h | h
        · exact absurd h hd40
        · right
          set d := φ^[m] η
          have hstep' := hstep d h0 hd40'.le
          have he0 : 0 ≤ κ * d * (1 - 5 / 2 * d) :=
            mul_nonneg (mul_nonneg (by linarith) h0) (by linarith)
          have hψ : κ * d * (1 - 5 / 2 * d) + 10 * (κ * d * (1 - 5 / 2 * d)) ^ 2 ≤
              φ d + 10 * (φ d) ^ 2 := by nlinarith
          have h15 : 15 / 16 ≤ 1 - 5 / 2 * d := by linarith
          have hsq : (15 / 16 : ℝ) ^ 2 ≤ (1 - 5 / 2 * d) ^ 2 := pow_le_pow_left₀ (by norm_num) h15 2
          have hpos : 0 ≤ 10 * κ * (1 - 5 / 2 * d) ^ 2 - 25 / 2 := by nlinarith
          have hexp : κ * d * (1 - 5 / 2 * d) + 10 * (κ * d * (1 - 5 / 2 * d)) ^ 2 -
              κ * (d + 10 * d ^ 2) = κ * d ^ 2 * (10 * κ * (1 - 5 / 2 * d) ^ 2 - 25 / 2) := by
            ring
          have hgrow : κ * (d + 10 * d ^ 2) ≤
              κ * d * (1 - 5 / 2 * d) + 10 * (κ * d * (1 - 5 / 2 * d)) ^ 2 := by
            nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ κ) (sq_nonneg d)) hpos]
          calc κ ^ (m + 1) * (η + 10 * η ^ 2) = κ * (κ ^ m * (η + 10 * η ^ 2)) := by ring
            _ ≤ κ * (d + 10 * d ^ 2) := mul_le_mul_of_nonneg_left h (by linarith)
            _ ≤ _ := hgrow
            _ ≤ _ := hψ
  obtain ⟨⟨h0, -⟩, hor⟩ := claim n
  rcases hor with h | h
  · exact h
  · by_contra hlt
    have hlt' : φ^[n] η < 1 / 40 := not_le.mp hlt
    have h1 : φ^[n] η + 10 * (φ^[n] η) ^ 2 < 1 / 32 := by nlinarith
    have h2 : κ ^ n * η ≤ κ ^ n * (η + 10 * η ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg (by linarith) n)
    linarith

/-- **Phase 2.** If `φ` multiplies distances in `[a, T)` by at least `λ ≥ 1` and keeps `[T, D]`
above `T`, then `n` steps from `d ≥ a` reach `T` once `λ^n a ≥ T`. -/
theorem phaseB (φ : ℝ → ℝ) (lam a T D : ℝ) (hlam : 1 ≤ lam)
    (hmaps : ∀ d, a ≤ d → d ≤ D → a ≤ φ d ∧ φ d ≤ D)
    (hgrow : ∀ d, a ≤ d → d < T → lam * d ≤ φ d)
    (hstay : ∀ d, T ≤ d → d ≤ D → T ≤ φ d)
    {d : ℝ} (had : a ≤ d) (hdD : d ≤ D) {n : ℕ} (hn : T ≤ lam ^ n * a) : T ≤ φ^[n] d := by
  have claim : ∀ m : ℕ, (a ≤ φ^[m] d ∧ φ^[m] d ≤ D) ∧ (T ≤ φ^[m] d ∨ lam ^ m * a ≤ φ^[m] d) := by
    intro m
    induction m with
    | zero => exact ⟨⟨had, hdD⟩, Or.inr (by simpa using had)⟩
    | succ m ih =>
      obtain ⟨⟨h0, h1⟩, hor⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨hmaps _ h0 h1, ?_⟩
      by_cases hT : T ≤ φ^[m] d
      · exact Or.inl (hstay _ hT h1)
      · right
        rcases hor with h | h
        · exact absurd h hT
        · have := hgrow _ h0 (not_le.mp hT)
          calc lam ^ (m + 1) * a = lam * (lam ^ m * a) := by ring
            _ ≤ lam * φ^[m] d := mul_le_mul_of_nonneg_left h (by linarith)
            _ ≤ _ := this
  rcases (claim n).2 with h | h
  · exact h
  · exact hn.trans h

/-- Conjugating by a translation above the fixed point. -/
theorem iterate_upper (c : ℝ) (n : ℕ) (d : ℝ) :
    (fun d => valiantMap (c + d) - c)^[n] d = valiantMap^[n] (c + d) - c := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    congr 2
    ring

/-- Conjugating by a reflection below the fixed point. -/
theorem iterate_lower (c : ℝ) (n : ℕ) (d : ℝ) :
    (fun d => c - valiantMap (c - d))^[n] d = c - valiantMap^[n] (c - d) := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    congr 2
    ring

end Valiant

end ExplicitMajority
