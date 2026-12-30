import Majority.Background.Cube

/-!
# Edge counting for a subcube partition


We check the deterministic part of the partition lemma. The two assumptions
on the internal potentials come from subadditivity inside each cell.
All functionals are unnormalized, i.e. multiplied by the size of the cube.
-/

namespace GeneralEdges
open Majority Finset
noncomputable section

/-- 0 and 1 force the corresponding value. 2 returns the fallback bit. -/
abbrev State := Fin 3 × Bool
def out (x : State) : Bool := if x.1 = 2 then x.2 else decide (x.1 = 1)
def lo (x : State) : Bool := decide (x.1 = 1)
def hi (x : State) : Bool := decide (x.1 ≠ 0)
def fb (x : State) : Bool := x.2
def step (x y : State) : ℤ := if x.1 = y.1 then 0 else 1
def hidden (x y : State) : ℤ := if x.1 = 2 ∨ x.2 = y.2 then 0 else 1
def toll (x y : State) : ℤ := 2 * step x y + hidden x y
def face (g : State → Bool) (x y z t : State) : ℤ :=
  |((g x).toNat : ℤ) - (g y).toNat - (g z).toNat + ((g t).toNat : ℤ)|
/-- Combined form of the mixed term, hidden term and selector edge square. -/
def tax (x y z : State) : ℤ :=
  3*(step x y*hidden x z + step x z*hidden x y) -
    hidden x y*hidden x z - 26*step x y*step x z

set_option maxHeartbeats 1000000 in
theorem face_certificate : ∀ x y z t : State,
    4*(face out x y z t-face fb x y z t) ≤
    116*(face lo x y z t+face hi x y z t) +
    (tax x y z+tax y x t+tax z t x+tax t z y) := by decide +kernel

theorem external_certificate : ∀ x y z t : State,
    face out x y z t-face fb x y z t ≤ toll x z + toll y t := by decide +kernel

theorem flip_face : ∀ x y z t : State,
    face out x y z t-face fb x y z t ≤ toll x y + toll z t := by decide +kernel

theorem toll_range : ∀ x y : State, 0 ≤ toll x y ∧ toll x y ≤ 3 := by decide +kernel

abbrev Cube (n : Type) := n → Bool
variable {n : Type} [Fintype n] [DecidableEq n]
abbrev turn (x : Cube n) (i : n) := flipAt i x
theorem turn_flip (x : Cube n) (i : n) : turn (turn x i) i = x := flipAt_flipAt i x
theorem turn_comm (x : Cube n) (i j : n) : turn (turn x i) j = turn (turn x j) i :=
  flipAt_comm j i x

abbrev Mask (n : Type) := Cube n → n → Bool
abbrev Data (n : Type) := Cube n → State
abbrev Array3 (n : Type) := Cube n → n → n → ℝ

/-- Unqueried directions stay in the same leaf of the partition tree. -/
def Stable (Q : Mask n) := ∀ x i, Q x i = false → Q (turn x i) = Q x
def free (Q : Mask n) (x : Cube n) (i : n) : ℝ := if Q x i then 0 else 1
def ask (Q : Mask n) (x : Cube n) (i : n) : ℝ := if Q x i then 1 else 0
def inside (Q : Mask n) (x : Cube n) (i j : n) := free Q x i * free Q x j

def cost (P : Data n) (g : State → Bool) (x : Cube n) (i j : n) : ℝ :=
  face g (P x) (P (turn x i)) (P (turn x j)) (P (turn (turn x i) j))
def atCorner (P : Data n) (x : Cube n) (i j : n) : ℝ :=
  tax (P x) (P (turn x i)) (P (turn x j))
def edgeToll (P : Data n) (x : Cube n) (j : n) : ℝ :=
  toll (P x) (P (turn x j))
def total3 (F : Array3 n) := ∑ x, ∑ i, ∑ j, F x i j
def phi (P : Data n) (g : State → Bool) := total3 (cost P g)/2
def interior (Q : Mask n) (P : Data n) (g : State → Bool) :=
  total3 (fun x i j => inside Q x i j * cost P g x i j)/2

def w (Q : Mask n) (x : Cube n) := ∑ i, ask Q x i
def u (Q : Mask n) (P : Data n) (x : Cube n) :=
  ∑ i, free Q x i * (step (P x) (P (turn x i)) : ℝ)
def v (Q : Mask n) (P : Data n) (x : Cube n) :=
  ∑ i, free Q x i * (hidden (P x) (P (turn x i)) : ℝ)

variable {Q : Mask n} (hQ : Stable Q) (P : Data n)

theorem ask_nn (x : Cube n) (i : n) : 0 ≤ ask Q x i := by unfold ask; split <;> norm_num
theorem inside_nn (x : Cube n) (i j : n) : 0 ≤ inside Q x i j := by
  unfold inside free; split_ifs <;> norm_num
theorem toll_nn (x : Cube n) (j : n) : 0 ≤ edgeToll P x j :=
  by unfold edgeToll; exact_mod_cast (toll_range (P x) (P (turn x j))).1

include hQ in
theorem ask_flip (x : Cube n) (i : n) : ask Q (turn x i) i = ask Q x i := by
  cases e : Q x i with
  | false => unfold ask; rw [hQ _ _ e]
  | true =>
    cases h : Q (turn x i) i with
    | true => simp [ask,h,e]
    | false =>
      have he := hQ _ _ h
      rw [turn_flip] at he
      rw [← he,e] at h
      contradiction

include hQ in
theorem inside_flip (x : Cube n) (i j : n) :
    inside Q (turn x i) i j = inside Q x i j := by
  cases e : Q x i with
  | false => unfold inside free; rw [hQ _ _ e]
  | true =>
    have h := ask_flip hQ x i
    simp [ask,e] at h
    simp [inside,free,e,h]

include hQ in
theorem inside_flip' (x : Cube n) (i j : n) :
    inside Q (turn x j) i j = inside Q x i j := by
  simpa only [inside, mul_comm] using inside_flip hQ x j i

theorem flip_sum (f : Cube n → ℝ) (i : n) :
    ∑ x, f (turn x i) = ∑ x, f x :=
  Equiv.sum_comp (⟨(turn · i), (turn · i), (turn_flip · i), (turn_flip · i)⟩ :
    Cube n ≃ Cube n) f

theorem permute₁ (F : Array3 n) :
    total3 (fun x i j => F (turn x i) i j) = total3 F := by
  unfold total3
  rw [sum_comm, sum_comm (f := fun x i => ∑ j, F x i j)]
  exact sum_congr rfl fun i _ => flip_sum (fun x => ∑ j, F x i j) i

theorem swap (F : Array3 n) : total3 (fun x i j => F x j i) = total3 F :=
  sum_congr rfl fun _ _ => sum_comm
theorem permute₂ (F : Array3 n) :
    total3 (fun x i j => F (turn x j) i j) = total3 F := by
  rw [← swap, ← swap F]
  exact permute₁ (fun x i j => F x j i)

theorem total3_le {F H : Array3 n} (e : ∀ x i j, F x i j ≤ H x i j) : total3 F ≤ total3 H :=
  sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => e x i j

theorem calc_corner (x : Cube n) :
    (∑ i, ∑ j, inside Q x i j * atCorner P x i j) =
    6*u Q P x*v Q P x - (v Q P x)^2 - 26*(u Q P x)^2 := by
  rw [show 6*u Q P x*v Q P x = 3*(u Q P x*v Q P x + v Q P x*u Q P x) by ring]
  unfold u v
  simp only [sq, sum_mul_sum]
  simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  unfold inside atCorner tax
  push_cast
  ring

def charge (Q : Mask n) (P : Data n) (x : Cube n) (i j : n) :=
  inside Q x i j * atCorner P x i j
def part (Q : Mask n) (P : Data n) (g : State → Bool) (x : Cube n) (i j : n) :=
  inside Q x i j * cost P g x i j

include hQ in
theorem one_face (x : Cube n) (i j : n) :
    4*(part Q P out x i j - part Q P fb x i j) ≤
    116*(part Q P lo x i j + part Q P hi x i j) +
    (charge Q P x i j + charge Q P (turn x i) i j +
     charge Q P (turn x j) i j +
     charge Q P (turn (turn x i) j) i j) := by
  have h := (Int.cast_le (R := ℝ)).mpr
    (face_certificate (P x) (P (turn x i)) (P (turn x j))
      (P (turn (turn x i) j)))
  push_cast at h
  unfold part cost charge atCorner
  rw [inside_flip' hQ (turn x i),inside_flip hQ,inside_flip' hQ,
      turn_flip, turn_flip, turn_comm x j i,
      turn_flip, turn_comm (turn x i) j i,
      turn_flip]
  linarith only [mul_le_mul_of_nonneg_left h (inside_nn (Q := Q) x i j)]

include hQ in
theorem interior_le :
    interior Q P out - interior Q P fb ≤
      29*(interior Q P lo + interior Q P hi) +
      ∑ x, (3*u Q P x*v Q P x - (v Q P x)^2/2 - 13*(u Q P x)^2) := by
  have h := total3_le (one_face hQ P)
  have e := permute₁ (charge Q P)
  have e' := permute₂ (charge Q P)
  have e'' := permute₁ (fun x i j => charge Q P (turn x j) i j)
  have z : total3 (charge Q P) = 2 * ∑ x, (3*u Q P x*v Q P x - (v Q P x)^2/2 - 13*(u Q P x)^2) := by
    rw [mul_sum]
    apply sum_congr rfl; intro x _
    unfold charge
    rw [calc_corner]; ring
  unfold total3 at h e e' e'' z
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  rw [e,e'',e'] at h
  unfold part at h
  unfold interior total3
  linarith only [h,z]

def paid (Q : Mask n) (P : Data n) (x : Cube n) (i j : n) :=
  ask Q x i * edgeToll P x j

include hQ in
theorem one_boundary (x : Cube n) (i j : n) :
    cost P out x i j - cost P fb x i j ≤ part Q P out x i j - part Q P fb x i j +
    (paid Q P x i j + paid Q P (turn x i) i j +
     paid Q P x j i + paid Q P (turn x j) j i) := by
  have e : cost P out x i j - cost P fb x i j ≤
      edgeToll P x j + edgeToll P (turn x i) j := by
    unfold cost edgeToll
    exact_mod_cast external_certificate _ _ _ _
  have e' : cost P out x i j - cost P fb x i j ≤
      edgeToll P x i + edgeToll P (turn x j) i := by
    unfold cost edgeToll
    rw [turn_comm x j i]
    exact_mod_cast flip_face _ _ _ _
  unfold part paid
  rw [ask_flip hQ, ask_flip hQ]
  cases a : Q x i <;> cases b : Q x j <;>
    simp only [inside, free, ask, a, b, Bool.false_eq_true, ↓reduceIte,
      zero_mul, one_mul, add_zero, zero_add] <;>
    linarith only [e, e', toll_nn P x j, toll_nn P (turn x i) j]

theorem paid_le : total3 (paid Q P) ≤ ∑ x, w Q x * (3*w Q x + 2*u Q P x + v Q P x) := by
  unfold total3
  apply sum_le_sum
  intro x _
  have he : ∑ j, edgeToll P x j ≤ 3*w Q x + 2*u Q P x + v Q P x := by
    unfold w u v
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro j _
    unfold edgeToll
    cases e : Q x j with
    | true =>
      simp only [free,ask,e,↓reduceIte,zero_mul,mul_zero,add_zero,mul_one]
      exact_mod_cast (toll_range (P x) (P (turn x j))).2
    | false =>
      simp [free,ask,e,toll]
  unfold paid
  simp only [← mul_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_left he (sum_nonneg fun i _ => ask_nn x i)

include hQ in
theorem outside_le :
    phi P out - phi P fb ≤ interior Q P out - interior Q P fb +
      ∑ x, 2*w Q x*(3*w Q x+2*u Q P x+v Q P x) := by
  have h := total3_le (one_boundary hQ P)
  have e := permute₁ (paid Q P)
  have e' := swap (paid Q P)
  have e'' := permute₂ (fun x i j => paid Q P x j i)
  have z := paid_le (Q := Q) P
  unfold total3 at h e e' e'' z
  simp only [sum_add_distrib, sum_sub_distrib] at h
  rw [e,e'',e'] at h
  unfold part at h
  unfold phi interior total3
  simp only [mul_assoc (2:ℝ), ← mul_sum]
  linarith only [h,z]

/-- A pointwise sum of squares combines the two inequalities without square roots. -/
theorem square_budget {s : ℝ} (hs : 0 < s) (w u v : ℝ) :
    2*w*(3*w+2*u+v)+s*(3*u*v-v^2/2-13*u^2) ≤ (6+5/s)*w^2 := by
  field_simp
  linarith only [sq_nonneg (3*s*u-s*v/2),sq_nonneg (2*s*u-w),sq_nonneg (s*v/2-2*w)]

include hQ in
/-- The partition estimate. The hypotheses on internal faces follow by
applying subadditivity on each cell. B is the cost of the other tests. -/
theorem partition_bound {B η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (hg : interior Q P out - interior Q P fb ≤ B)
    (ha : interior Q P lo + interior Q P hi ≤ 2*B) :
    phi P out ≤ phi P fb + (1+η)*B + 299/η * ∑ x, (w Q x)^2 := by
  let s := η/57
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := by unfold s; linarith
  have hz := sum_le_sum (s := univ) fun x _ => square_budget hs (w Q x) (u Q P x) (v Q P x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hz
  have e : 6+5/s ≤ 299/η := by unfold s; field_simp; linarith
  have e' := mul_le_mul_of_nonneg_right e (sum_nonneg (s := univ) (fun x _ => sq_nonneg (w Q x)))
  have he := mul_le_mul_of_nonneg_left (interior_le hQ P) hs.le
  have he' := mul_le_mul_of_nonneg_left ha hs.le
  have he'' := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hs')
  have hid : η = 57*s := by unfold s; ring
  linarith only [he,he',he'',outside_le hQ P,hz,e',congrArg (fun z => z*B) hid]
end
end GeneralEdges

/-- info: 'GeneralEdges.partition_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GeneralEdges.partition_bound
