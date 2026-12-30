import ExplicitMajority.Threshold
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Cube geometry and the edge-corrected sensitivity score.
Weights are unnormalized, so no division by the partition function is needed. -/

open Finset ExplicitMajority
namespace MajorityLower
noncomputable section
variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Fn (n : ℕ) := Cube n → Bool

def flip (x : Cube n) (i : Fin n) : Cube n := fun j => if j = i then !x j else x j

@[simp] theorem flip_self (x : Cube n) (i : Fin n) : flip x i i = !x i := by simp [flip]

@[simp] theorem flip_flip (x : Cube n) (i : Fin n) : flip (flip x i) i = x := by
  funext j; by_cases h : j = i <;> simp [flip, h]

theorem flip_comm (x : Cube n) (i j : Fin n) : flip (flip x i) j = flip (flip x j) i := by
  funext k; unfold flip; split_ifs <;> simp_all

def Mono (f : Fn n) : Prop :=
  ∀ ⦃x y : Cube n⦄, (∀ i, x i = true → y i = true) → f x = true → f y = true

theorem Mono.up {f : Fn n} (hf : Mono f) {x : Cube n} {i : Fin n} (hi : x i = false)
    (hx : f x = true) : f (flip x i) = true :=
  hf (by intro j hj; by_cases e : j = i; · subst j; simp [hi] at hj
         · simp [flip, e, hj]) hx

theorem Mono.down {f : Fn n} (hf : Mono f) {x : Cube n} {i : Fin n} (hi : x i = true)
    (hx : f x = false) : f (flip x i) = false := by
  by_contra! h
  have H : f x = true := hf (x := flip x i) (by
    intro j hj; by_cases e : j = i
    · exact e.symm ▸ hi
    · simpa [flip, e] using hj) (by simpa using h)
  simp [hx] at H

theorem Mono.broken {f : Fn n} (hf : Mono f) {x : Cube n} {i : Fin n}
    (h : f x = true) (e : f (flip x i) = false) : x i = true := by
  cases hi : x i
  · simp [hf.up hi h] at e
  · rfl

theorem Mono.restored {f : Fn n} (hf : Mono f) {x : Cube n} {i : Fin n}
    (h : f x = false) (e : f (flip x i) = true) : x i = false := by
  cases hi : x i
  · rfl
  · simp [hf.down hi h] at e

def piv (f : Fn n) (x : Cube n) := univ.filter (fun i => f (flip x i) ≠ f x)
def deg (f : Fn n) (x : Cube n) : ℝ := (piv f x).card
theorem deg_nn (f : Fn n) (x : Cube n) : 0 ≤ deg f x := by unfold deg; positivity

def q : ℝ := 50857 / 20000
def p : ℝ := 30857 / 20000
def r : ℝ := 10857 / 20000
def rho : ℝ := 60001 / 60000

theorem q_pos : 0 < q := by norm_num [q]
theorem p_pos : 0 < p := by norm_num [p]
theorem r_pos : 0 < r := by norm_num [r]
theorem rho_one : 1 ≤ rho := by norm_num [rho]
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem q_eq : q = p + 1 := by norm_num [q,p]
theorem p_eq : p = r + 1 := by norm_num [p,r]
theorem powq {d : ℝ} (hd : 0 ≤ d) : d ^ q = d ^ p * d := by
  rw [q_eq, Real.rpow_add_of_nonneg hd p_pos.le zero_le_one, Real.rpow_one]

structure Good (μ : Cube n → ℝ) : Prop where
  pos : ∀ x, 0 < μ x
  step : ∀ x i, μ x ≤ rho * μ (flip x i)

def edge (μ : Cube n → ℝ) (f : Fn n) (x : Cube n) (i : Fin n) : ℝ :=
  min (μ x) (μ (flip x i)) * min (deg f x) (deg f (flip x i)) ^ p

def moment (μ : Cube n → ℝ) (f : Fn n) : ℝ := ∑ x, μ x * deg f x ^ q
def penalty (μ : Cube n → ℝ) (f : Fn n) : ℝ :=
  ∑ x, ∑ i ∈ piv f x, edge μ f x i

/-- The two endpoints each count the edge once. -/
def score (θ : ℝ) (μ : Cube n → ℝ) (f : Fn n) : ℝ :=
  moment μ f - (θ / 2) * penalty μ f

theorem penalty_bounds {μ : Cube n → ℝ} (hm : Good μ) (f : Fn n) :
    0 ≤ penalty μ f ∧ penalty μ f ≤ moment μ f := by
  constructor
  · apply sum_nonneg; intro x _; apply sum_nonneg; intro i _
    exact mul_nonneg (le_min (hm.pos x).le (hm.pos _).le)
      (Real.rpow_nonneg (le_min (deg_nn f x) (deg_nn f _)) _)
  · apply sum_le_sum
    intro x _
    calc
      _ ≤ ∑ _i ∈ piv f x, μ x * deg f x ^ p := by
        apply sum_le_sum
        intro i _
        have h := le_min (deg_nn f x) (deg_nn f (flip x i))
        exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow h (min_le_left _ _) p_pos.le)
          (Real.rpow_nonneg h _) (hm.pos x).le
      _ = _ := by rw [sum_const, nsmul_eq_mul, powq (deg_nn f x)]; unfold deg; ring

theorem score_ge {θ : ℝ} (ht : 0 ≤ θ) {μ : Cube n → ℝ} (hm : Good μ) (f : Fn n) :
    (1 - θ / 2) * moment μ f ≤ score θ μ f := by
  unfold score
  nlinarith [(penalty_bounds hm f).2]

def meet (f g : Fn n) : Fn n := fun x => f x && g x
def join (f g : Fn n) : Fn n := fun x => f x || g x
def rev (x : Cube n) : Cube n := fun i => !x i
def dual (f : Fn n) : Fn n := fun x => !f (rev x)

@[simp] theorem rev_rev (x : Cube n) : rev (rev x) = x := by funext; simp [rev]
@[simp] theorem rev_flip (x : Cube n) (i : Fin n) : rev (flip x i) = flip (rev x) i := by
  funext j; by_cases h : j = i <;> simp [rev, flip, h]

theorem Mono.dual_mono {f : Fn n} (hf : Mono f) : Mono (dual f) := by
  intro x y h hx
  simp only [dual, Bool.not_eq_true'] at hx ⊢
  by_contra! hy
  have z : f (rev x) = true := hf (x := rev y) (by
    intro i hi
    simp only [rev, Bool.not_eq_true'] at hi ⊢
    cases e : x i
    · rfl
    · simp [h i e] at hi) (by simpa using hy)
  simp [hx] at z

theorem Good.rev_good {μ : Cube n → ℝ} (hm : Good μ) : Good (μ ∘ rev) :=
  ⟨fun x => hm.pos _, fun x i => by simpa using hm.step (rev x) i⟩

@[simp] theorem piv_dual (f : Fn n) (x : Cube n) : piv (dual f) x = piv f (rev x) := by
  ext i; simp [piv, dual]
@[simp] theorem deg_dual (f : Fn n) (x : Cube n) : deg (dual f) x = deg f (rev x) := by
  simp [deg]

theorem sum_rev (F : Cube n → ℝ) : ∑ x, F (rev x) = ∑ x, F x :=
  Equiv.sum_comp (⟨rev,rev,rev_rev,rev_rev⟩ : Cube n ≃ Cube n) F

theorem score_dual (θ : ℝ) (μ : Cube n → ℝ) (f : Fn n) :
    score θ (μ ∘ rev) (dual f) = score θ μ f := by
  unfold score moment penalty edge
  simp only [Function.comp_apply, piv_dual, deg_dual, rev_flip]
  rw [← sum_rev (fun x => μ x * deg f x ^ q),
      ← sum_rev (fun x => ∑ i ∈ piv f x, min (μ x) (μ (flip x i)) *
        min (deg f x) (deg f (flip x i)) ^ p)]

/-- Single dimension, all weights. -/
def AndLaw (n : ℕ) (θ : ℝ) : Prop :=
  ∀ (μ : Cube n → ℝ), Good μ → ∀ f g : Fn n, Mono f → Mono g →
    score θ μ (meet f g) ≤ score θ μ f + score θ μ g

theorem orLaw {θ : ℝ} (h : AndLaw n θ) (μ : Cube n → ℝ) (hm : Good μ)
    (f g : Fn n) (hf : Mono f) (hg : Mono g) :
    score θ μ (join f g) ≤ score θ μ f + score θ μ g := by
  have l : meet (dual f) (dual g) = dual (join f g) := by
    funext x; simp [meet, dual, join]
  have a := h _ hm.rev_good _ _ hf.dual_mono hg.dual_mono
  rwa [l, score_dual, score_dual, score_dual] at a

def value (F : Formula (Fin n)) : Fn n := fun x => F.eval x
theorem value_mono (F : Formula (Fin n)) : Mono (value F) :=
  fun _ _ h => F.eval_mono h

theorem piv_var (i : Fin n) (x : Cube n) : piv (value (.var i)) x = {i} := by
  ext j; by_cases e : i = j <;> simp [piv, flip, value, e, Ne.symm]

/-- Charge each occurrence the same price, using any bound on a variable's score. -/
theorem score_le_price {θ : ℝ} (h : AndLaw n θ) {μ : Cube n → ℝ}
    (hm : Good μ) {price : ℝ} (hv : ∀ i : Fin n, score θ μ (value (.var i)) ≤ price)
    (F : Formula (Fin n)) : score θ μ (value F) ≤ (F.leaves : ℝ) * price := by
  induction F with
  | var i => simpa only [Formula.leaves, Nat.cast_one, one_mul] using hv i
  | const b =>
    simp [score, moment, penalty, deg, piv, value, Real.zero_rpow q_pos.ne']
  | and F G ih jh =>
    refine (h μ hm _ _ (value_mono F) (value_mono G)).trans ?_
    simpa only [Formula.leaves, Nat.cast_add, add_mul] using add_le_add ih jh
  | or F G ih jh =>
    refine (orLaw h μ hm _ _ (value_mono F) (value_mono G)).trans ?_
    simpa only [Formula.leaves, Nat.cast_add, add_mul] using add_le_add ih jh

theorem score_le_leaves {θ : ℝ} (ht : 0 ≤ θ) (h : AndLaw n θ) {μ : Cube n → ℝ}
    (hm : Good μ) (F : Formula (Fin n)) :
    score θ μ (value F) ≤ (F.leaves : ℝ) * ∑ x, μ x := by
  refine score_le_price h hm ?_ F
  intro i
  refine (sub_le_self _ (mul_nonneg (by positivity : 0 ≤ θ/2)
    (penalty_bounds hm (value (.var i))).1)).trans ?_
  simp [moment, deg, piv_var]
end
end MajorityLower
