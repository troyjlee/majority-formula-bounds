import ExplicitMajority.Global.Sampling

/-!
# The shrinking density reader

The first layer uses an exact majority in each neighborhood. Subsequent layers
use the constant-gap gates and keep the first ceil(n/B) neighborhoods. The final
cyclic rotation minimizes the charge under the given input costs.
-/

namespace ExplicitMajority.Global.Reader

open Formula Mixer

structure Params where
  B : ℕ
  h₀ : ℕ
  h : ℕ
  two : 2 ≤ B

namespace Params

variable (P : Params)

def next (n : ℕ) := (n + P.B - 1) / P.B

theorem pos : 0 < P.B := by have := P.two; omega

theorem next_le (n : ℕ) : P.next n ≤ n := by
  apply Nat.le_of_lt_succ
  rw [next, Nat.div_lt_iff_lt_mul P.pos, Nat.succ_mul]
  have := Nat.le_mul_of_pos_right n P.pos
  have := P.two
  omega

theorem le_mul (n : ℕ) : n ≤ P.next n * P.B := by
  have h := Nat.div_add_mod' (n + P.B - 1) P.B
  have := Nat.mod_lt (n + P.B - 1) P.pos
  unfold next
  omega

theorem next_pos {n : ℕ} (hn : 0 < n) : 0 < P.next n :=
  Nat.pos_of_ne_zero fun he => by
    have h := P.le_mul n
    rw [he, zero_mul] at h
    omega

theorem next_pow {n t : ℕ} (ht : n ≤ P.B ^ (t + 1)) : P.next n ≤ P.B ^ t := by
  apply Nat.le_of_lt_succ
  rw [next, Nat.div_lt_iff_lt_mul P.pos, Nat.succ_mul, ← pow_succ]
  have := P.pos
  omega

def first := thresholdGate (2^P.h₀) (2^P.h₀ / 2 + 1)
def small := gate (2^P.h) (by positivity)

/-- The two numerical requirements on the degrees of the sampling graphs. -/
structure Degrees (G : ℕ) : Prop where
  pos : 0 < G
  first : 4 * (36 * ((P.h₀ : ℝ) + 1)^2) ≤ 2^P.h₀ * ((G : ℝ)⁻¹)^2
  small : 4 * (36 * ((P.h : ℝ) + 1)^2) * P.B ≤ 2^P.h * (1/8 : ℝ)^2

variable (σ : ∀ n : ℕ, Graph n)

def shrink : ℕ → (n : ℕ) → 0 < n → Formula (Fin n)
  | 0, _, hn => .var ⟨0, hn⟩
  | t+1, n, hn =>
    (shrink t (P.next n) (P.next_pos hn)).subst (layer (σ n) P.h P.small (P.next_le n))

def raw (n : ℕ) (hn : 0 < n) : Formula (Fin n) :=
  (P.shrink σ (Nat.clog P.B n) n hn).subst (layer (σ n) P.h₀ P.first (le_refl n))

def read (n : ℕ) (cost : Fin n → ℕ) : Formula (Fin n) :=
  if hn : 0 < n then bestRename (rotations n) cost (P.raw σ n hn) else .const false

theorem leaves_shrink (t n : ℕ) (hn : 0 < n) :
    (P.shrink σ t n hn).leaves = P.small.leaves ^ t := by
  induction t generalizing n with
  | zero => simp [shrink]
  | succ t ih =>
    simp only [shrink, leaves_subst, leaves_layer, charge_const_weight, ih, pow_succ']

theorem leaves_raw (n : ℕ) (hn : 0 < n) :
    (P.raw σ n hn).leaves = P.first.leaves * P.small.leaves ^ Nat.clog P.B n := by
  simp only [raw, leaves_subst, leaves_layer, charge_const_weight, leaves_shrink]

theorem charge_read (n : ℕ) (cost : Fin n → ℕ) :
    n * (P.read σ n cost).charge cost ≤
      (∑ i, cost i) * (P.first.leaves * P.small.leaves ^ Nat.clog P.B n) := by
  by_cases hn : 0 < n
  · rw [read, dite_eq_left hn, ← P.leaves_raw σ n hn]
    exact charge_bestRename_rotations cost _
  · simp [show n = 0 by omega]

variable {σ} {G : ℕ}

theorem shrink_correct (hs : ∀ n, 0 < n → Spectral (σ n)) (hd : P.Degrees G)
    (t n : ℕ) (hn : 0 < n) (ht : n ≤ P.B ^ t) (b : Bool) (x : Fin n → Bool)
    (hx : 4 * wrong b x ≤ n) : (P.shrink σ t n hn).eval x = b := by
  induction t generalizing n with
  | zero =>
    rw [pow_zero] at ht
    have he : n = 1 := by omega
    subst n
    change x ⟨0, hn⟩ = b
    by_contra he
    have hz : 0 < wrong b x := by
      unfold wrong weight
      exact Finset.card_pos.mpr
        ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩⟩
    omega
  | succ t ih =>
    rw [shrink, eval_subst]
    apply ih _ _ (P.next_pow ht)
    apply layer_correct (hs _ hn) P.h P.small (p := 1/4) (gap := 1/8) (by norm_num)
      _ hn (P.next_le n) b x
    · have hx' : (4 : ℝ) * wrong b x ≤ n := by exact_mod_cast hx
      linarith
    · have he : (n : ℝ) ≤ (P.next n : ℝ) * P.B := by exact_mod_cast P.le_mul n
      calc
        _ ≤ 4 * (36 * ((P.h : ℝ) + 1)^2) * ((P.next n : ℝ) * P.B) := by gcongr
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hd.small (Nat.cast_nonneg (α := ℝ) (P.next n))]
    · intro a y hy
      rw [show (1/4 + 1/8 : ℝ) = 3/8 by norm_num] at hy
      apply gate_eval
      simpa using hy

theorem raw_correct (hs : ∀ n, 0 < n → Spectral (σ n)) (hd : P.Degrees G)
    (n : ℕ) (hn : 0 < n) (b : Bool) (x : Fin n → Bool)
    (hx : (wrong b x : ℝ) ≤ (1/2 - (G : ℝ)⁻¹) * n) :
    (P.raw σ n hn).eval x = b := by
  rw [raw, eval_subst]
  apply P.shrink_correct hs hd _ _ hn (Nat.le_pow_clog P.two n)
  have hg := hd.pos
  apply layer_correct (hs _ hn) P.h₀ P.first (p := 1/2 - (G : ℝ)⁻¹) (gap := (G : ℝ)⁻¹)
    (by positivity) _ hn (le_refl n) b x hx
  · linarith [mul_le_mul_of_nonneg_right hd.first (Nat.cast_nonneg (α := ℝ) n)]
  · intro a y hy
    rw [sub_add_cancel] at hy
    apply exact_eval
    simpa using hy

theorem read_correct (hs : ∀ n, 0 < n → Spectral (σ n)) (hd : P.Degrees G)
    (n : ℕ) (cost : Fin n → ℕ) (hn : 0 < n) (b : Bool) (x : Fin n → Bool)
    (hx : 2 * (n : ℤ) ≤ G * ((n : ℤ) - 2 * wrong b x)) :
    (P.read σ n cost).eval x = b := by
  have hG : (0 : ℝ) < G := by exact_mod_cast hd.pos
  have he : (2 : ℝ) * n ≤ G * ((n : ℝ) - 2 * wrong b x) := by exact_mod_cast hx
  have hp : (wrong b x : ℝ) ≤ (1/2 - (G : ℝ)⁻¹) * n := by
    field_simp
    linarith
  rw [read, dite_eq_left hn]
  unfold bestRename
  split
  · rename_i s eq
    have hs' := List.argmin_mem eq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs'
    rw [eval_rename]
    apply P.raw_correct hs hd
    have : NeZero n := ⟨hn.ne'⟩
    have hrot := weight_comp_rotate (fun i => x i != b) r
    unfold wrong at hp ⊢
    rw [← hrot] at hp
    exact hp
  · exact P.raw_correct hs hd _ _ _ _ hp

/-- Weighted multiplier for the reader, before upper bounding the two gate sizes. -/
noncomputable def multiplier (n : ℕ) : ℝ :=
  (P.first.leaves : ℝ) * (P.small.leaves : ℝ) ^ Nat.clog P.B n / n

theorem isDensityReader (hs : ∀ n, 0 < n → Spectral (σ n)) (hd : P.Degrees G) :
    IsDensityReader G P.multiplier (P.read σ) where
  accepts n cost x hn hx := by
    apply P.read_correct hs hd n cost hn true x
    have he : (weight x : ℤ) + wrong true x = n := by exact_mod_cast wrong_true x
    rw [show (n : ℤ) - 2 * wrong true x = 2 * weight x - n by omega]
    exact hx
  rejects n cost x hn hx := by
    apply P.read_correct hs hd n cost hn false x
    rwa [wrong_false]
  cost n cost := by
    by_cases hn : 0 < n
    · have he := P.charge_read σ n cost
      unfold multiplier
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (n : ℝ), mul_comm _ (∑ i, _)]
      exact_mod_cast he
    · simp [read, show n = 0 by omega]

end Params

end ExplicitMajority.Global.Reader
