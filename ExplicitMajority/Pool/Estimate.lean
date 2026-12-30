import ExplicitMajority.Pool.Band
import ExplicitMajority.Routing.Mixed

/-!
# Charged pooling

Mark counts are proof data. The wiring in Deal and Band depends only on the
shape, the row permutations and the padding. Its squared deviation bound has
no additive term, including on the last partial row.
-/

namespace ExplicitMajority.Pool

open Finset Routing Mixer

variable {r : ℕ} {ι : Type} [Fintype ι]

noncomputable def variation (y : Fin r → ℕ) (mass : ℕ) : ℝ :=
  ∑ j, ((y j : ℝ) - (mass:ℝ) / r)^2

theorem variation_sum (y : ι → Fin r → ℕ) (m : ι → ℕ) :
    variation (fun j => ∑ i, y i j) (∑ i, m i) ≤
      Fintype.card ι * ∑ i, variation (y i) (m i) := by
  unfold variation
  simp only [Nat.cast_sum, sum_div]
  simpa only [card_univ] using
    sum_var_le univ (fun i j => (y i j:ℝ)) (fun i => (m i:ℝ)/r)

theorem tails {y : Fin r → ℕ} {m : ℕ} {V z : ℝ} (hv : variation y m ≤ V)
    (hz : 0 < z) (hm : 2*((m:ℝ)/r) ≤ z) :
    (∑ j, max ((y j:ℝ) - z) 0) ≤ V / (2*z) ∧
      (∑ j, |(y j:ℝ) - (m:ℝ)/r|) ≤ √(r*V) := by
  refine ⟨(sum_tail_le_sq univ (fun j => (y j:ℝ)) hz hm).trans
    (div_le_div_of_nonneg_right hv (by positivity)), ?_⟩
  have ht := sum_abs_le_sqrt univ (fun j => (y j:ℝ) - (m:ℝ)/r)
  rw [card_univ, Fintype.card_fin] at ht
  exact ht.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity)))

/-- The mark lengths in each of the sorted lists of a single type. -/
structure Profile (r : ℕ) where
  shape : Shape r
  a : Fin shape.g → Fin shape.k → ℕ
  bound : ∀ i j, a i j ≤ shape.h

namespace Profile

variable (X : Profile r)

def marks := ∑ i, ∑ j, X.a i j
def charge := X.shape.g * X.marks
def count (π : ℕ → Equiv.Perm (Fin r)) (j : Fin r) := ∑ i, X.shape.count π (X.a i) j

theorem marks_le : X.marks ≤ X.charge := Nat.le_mul_of_pos_left _ X.shape.gp

theorem charge_eq : r*X.charge = max r X.shape.lists * X.marks := by
  rw [charge, ← mul_assoc, mul_comm r, X.shape.factor]

theorem count_sum (π : ℕ → Equiv.Perm (Fin r)) : ∑ j, X.count π j = X.marks := by
  unfold count
  rw [sum_comm]
  exact sum_congr rfl fun i _ => X.shape.count_sum π _ (X.bound i)

theorem combine {w : ℕ} (y : Fin X.shape.g → Fin w → ℕ) {C : ℝ}
    (hv : ∀ i, variation (y i) (∑ j, X.a i j) ≤
      C * (∑ j, X.a i j : ℕ)) : variation (fun j => ∑ i, y i j) X.marks ≤ C * X.charge := by
  refine (variation_sum _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hv i)) (by positivity)).trans_eq ?_
  rw [Fintype.card_fin, ← mul_sum, charge, marks, Nat.cast_mul, Nat.cast_sum]
  ring

theorem variance (σ : Global.Reader.Graph r) (hs : Spectral σ) {p : ℕ}
    (hp : X.shape.rows ≤ p) :
    variation (X.count (rowPerm σ (Nat.clog 2 p))) X.marks ≤
      144 * ((Nat.clog 2 p:ℝ)+1)^5 * X.charge :=
  X.combine (fun i => X.shape.count (rowPerm σ (Nat.clog 2 p)) (X.a i)) fun i =>
    X.shape.variance σ hs hp _ (X.bound i)

end Profile

variable (X : ι → Profile r)

def height := ∑ i, (X i).shape.height
def volume := ∑ i, (X i).shape.lists * (X i).shape.h
def marks := ∑ i, (X i).marks
def charge := ∑ i, (X i).charge
def count (π : ℕ → Equiv.Perm (Fin r)) (j : Fin r) := ∑ i, (X i).count π j

theorem marks_le : marks X ≤ charge X :=
  sum_le_sum fun i _ => (X i).marks_le

/-- One reserved row per type suffices even when lists end inside a row. -/
theorem capacity : height X * r ≤ volume X + Fintype.card ι * r := by
  rw [height, sum_mul]
  simpa [volume, sum_add_distrib] using
    (sum_le_sum (s := univ) fun i _ => (X i).shape.height_le)

theorem fits {p : ℕ} (hr : 0 < r) (hp : volume X + Fintype.card ι * r ≤ p*r) :
    height X ≤ p := Nat.le_of_mul_le_mul_right ((capacity X).trans hp) hr

theorem rows_le (i : ι) : (X i).shape.rows ≤ height X :=
  (Nat.le_mul_of_pos_left _ (X i).shape.gp).trans
    (single_le_sum (f := fun k => (X k).shape.height) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem count_sum (π : ℕ → Equiv.Perm (Fin r)) : ∑ j, count X π j = marks X := by
  simp only [count]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (X i).count_sum π

theorem combine {w : ℕ} (y : ι → Fin w → ℕ) {C : ℝ}
    (hv : ∀ i, variation (y i) (X i).marks ≤ C * (X i).charge) :
    variation (fun j => ∑ i, y i j) (marks X) ≤ Fintype.card ι * C * charge X := by
  refine (variation_sum _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hv i)) (by positivity)).trans_eq ?_
  rw [← mul_sum, charge, Nat.cast_sum, mul_assoc]

/-- The charged pool lemma. The budget is the sum of the per-type charges. -/
theorem variance (σ : Global.Reader.Graph r) (hs : Spectral σ) {p : ℕ} (hp : height X ≤ p) :
    variation (count X (rowPerm σ (Nat.clog 2 p))) (marks X) ≤
      Fintype.card ι * (144 * ((Nat.clog 2 p:ℝ)+1)^5) * charge X :=
  combine X (fun i => (X i).count (rowPerm σ (Nat.clog 2 p))) fun i => (X i).variance σ hs ((rows_le X i).trans hp)

end ExplicitMajority.Pool
