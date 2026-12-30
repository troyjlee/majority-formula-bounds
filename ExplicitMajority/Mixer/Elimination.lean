import ExplicitMajority.Mixer.Nonbacktracking

/-!
# An exact rational test for positive semidefiniteness

Eliminate one coordinate at a time. If a pivot is zero, the rest of its row
must vanish. The Schur complement then just removes this row and column, since
division by zero in the field returns zero. Each smaller matrix is tabulated.
-/

namespace ExplicitMajority.Mixer.Elimination

abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

variable {n : ℕ}

abbrev Table (w : ℕ) := Vector (Vector ℚ w) w

def fill (A : Mat n) : Table n := Vector.ofFn fun i => Vector.ofFn (A i)

def read (T : Table n) : Mat n := fun i j => T[i.val][j.val]

@[simp] theorem read_fill (A : Mat n) : read (fill A) = A := by
  funext i j
  simp [read, fill]

def Sym (A : Mat n) : Prop := ∀ i j, A i j = A j i

noncomputable def form (A : Mat n) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, (A i j : ℝ) * x i * x j

def Positive (A : Mat n) : Prop := ∀ x : Fin n → ℝ, 0 ≤ form A x

def tail (A : Mat (n+1)) : Mat n := fun i j => A i.succ j.succ

def reduce (A : Mat (n+1)) : Mat n :=
  fun i j => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0

def valid (A : Mat (n+1)) : Bool :=
  decide (0 ≤ A 0 0 ∧ (A 0 0 = 0 → ∀ j : Fin n, A 0 j.succ = 0))

/-- Pass the stored entries to recursion so a lookup cannot rebuild earlier rows. -/
def checkTable : (n : ℕ) → Table n → Bool
  | 0, _ => true
  | n+1, T => valid (read T) && checkTable n (fill (reduce (read T)))

def check (n : ℕ) (A : Mat n) := checkTable n (fill A)

theorem check_step (A : Mat (n+1)) :
    check (n+1) A = (valid A && check n (reduce A)) := by
  rw [check, checkTable, read_fill]
  rfl

theorem reduce_sym {A : Mat (n+1)} (h : Sym A) : Sym (reduce A) := by
  intro i j
  simp only [reduce]
  rw [h i.succ j.succ, mul_comm]

noncomputable def dot (A : Mat (n+1)) (x : Fin n → ℝ) :=
  ∑ i, (A 0 i.succ : ℝ) * x i

theorem form_split {A : Mat (n+1)} (h : Sym A) (x : Fin (n+1) → ℝ) :
    form A x = (A 0 0 : ℝ) * (x 0)^2 + 2 * x 0 * dot A (fun i => x i.succ) +
      form (tail A) (fun i => x i.succ) := by
  unfold form dot tail
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
  have h₁ : (∑ i : Fin n, (A i.succ 0 : ℝ) * x i.succ * x 0) =
      x 0 * ∑ i : Fin n, (A 0 i.succ : ℝ) * x i.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i.succ 0]; ring
  have h₂ : (∑ i : Fin n, (A 0 i.succ : ℝ) * x 0 * x i.succ) =
      x 0 * ∑ i : Fin n, (A 0 i.succ : ℝ) * x i.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₁, h₂]
  ring

theorem form_cons {A : Mat (n+1)} (h : Sym A) (t : ℝ) (x : Fin n → ℝ) :
    form A (Fin.cons t x) = (A 0 0 : ℝ) * t^2 + 2*t*dot A x + form (tail A) x := by
  rw [form_split h]
  simp

theorem form_reduce (A : Mat (n+1)) (x : Fin n → ℝ) :
    form (reduce A) x = form (tail A) x - dot A x ^ 2 / A 0 0 := by
  unfold form reduce tail dot
  rw [sq, Finset.sum_mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [div_eq_mul_inv]
  ring

theorem positive_valid {A : Mat (n+1)} (hs : Sym A) (hp : Positive A) : valid A = true := by
  rw [valid, decide_eq_true_eq]
  constructor
  · have h := hp (Fin.cons (1:ℝ) (fun _ : Fin n => (0:ℝ)))
    rw [form_cons hs] at h
    simpa [form, dot] using h
  · intro ha j
    by_contra hn
    have hb : (A 0 j.succ : ℝ) ≠ 0 := by exact_mod_cast hn
    let x : Fin n → ℝ := fun i => if i = j then 1 else 0
    have hd : dot A x = A 0 j.succ := by simp [dot, x]
    have h := hp (Fin.cons (-(form (tail A) x + 1)/(2 * A 0 j.succ)) x)
    rw [form_cons hs, ha, hd, Rat.cast_zero, zero_mul, zero_add] at h
    have ht : 2 * (-(form (tail A) x + 1)/(2 * A 0 j.succ)) * (A 0 j.succ : ℝ) =
        -(form (tail A) x + 1) := by field_simp
    linarith

theorem positive_reduce {A : Mat (n+1)} (hs : Sym A) (hp : Positive A) :
    Positive (reduce A) := by
  intro x
  rw [form_reduce]
  have h := hp (Fin.cons (-dot A x / (A 0 0 : ℝ)) x)
  rw [form_cons hs] at h
  by_cases he : (A 0 0 : ℝ) = 0
  · simpa [he] using h
  have hx : (A 0 0:ℝ) * (-dot A x / (A 0 0 : ℝ)) ^ 2 +
      2 * (-dot A x / (A 0 0 : ℝ)) * dot A x = - (dot A x ^ 2 / (A 0 0:ℝ)) := by
    field_simp
    ring
  linarith

theorem positive_of_reduce {A : Mat (n+1)} (hs : Sym A) (hv : valid A = true)
    (hp : Positive (reduce A)) : Positive A := by
  intro x
  rw [valid, decide_eq_true_eq] at hv
  rw [form_split hs]
  let y := fun i : Fin n => x i.succ
  have h := hp y
  rw [form_reduce] at h
  rcases hv.1.eq_or_lt with he|ha
  · have hd : dot A y = 0 := by simp [dot, hv.2 he.symm]
    rw [hd, zero_pow (by decide), zero_div, sub_zero] at h
    change 0 ≤ (A 0 0:ℝ) * (x 0)^2 + 2*x 0 * dot A y + form (tail A) y
    simpa [hd, ← he] using h
  · have ha' : (0:ℝ) < A 0 0 := by exact_mod_cast ha
    have ht : (A 0 0 : ℝ) * (x 0 + dot A y / A 0 0)^2 =
        (A 0 0 : ℝ) * (x 0)^2 + 2*x 0 * dot A y + dot A y ^ 2 / A 0 0 := by
      field_simp
      ring
    have hx := mul_nonneg ha'.le (sq_nonneg (x 0 + dot A y / A 0 0))
    rw [ht] at hx
    change 0 ≤ (A 0 0:ℝ) * (x 0)^2 + 2*x 0 * dot A y + form (tail A) y
    linarith

/-- Exact over all real test vectors, including singular matrices. -/
theorem check_iff (A : Mat n) (hs : Sym A) : check n A = true ↔ Positive A := by
  induction n with
  | zero => simp [check, checkTable, Positive, form]
  | succ n ih =>
    rw [check_step, Bool.and_eq_true, ih _ (reduce_sym hs)]
    exact ⟨fun h => positive_of_reduce hs h.1 h.2,
      fun hp => ⟨positive_valid hs hp, positive_reduce hs hp⟩⟩

end ExplicitMajority.Mixer.Elimination
