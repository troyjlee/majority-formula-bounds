import ExplicitMajority.Side.Assembly
import ExplicitMajority.Routing.Mixed

/-!
# Initial wiring by two column sorts

There are r columns of height 2p. Sort each, use a permutation at each row,
and sort the resulting columns. The first p entries form the high sign. A
single prefix per column gives a suffix of high zeros and a prefix of low ones.
-/

namespace ExplicitMajority.Init

open Global Mixer Formula Finset

variable {p r h : ℕ}

theorem mixed_weight (π : ℕ → Equiv.Perm (Fin r)) (a : Fin r → ℕ) (ha : ∀ j, a j ≤ h)
    (k : Fin r) :
    weight (fun i : Fin h => decide (i.val < a ((π i.val).symm k))) =
      mixCount π (fun _ => 0) a k := by
  have hcolumn (j : Fin r) : ((Ico 0 (0+a j)).filter fun i => π i j = k).card =
      ∑ i ∈ range h, if i < a j then (if π i j = k then 1 else 0) else 0 := by
    have he : Ico 0 (0+a j) = (range h).filter (fun i => i < a j) := by
      ext i
      simp only [mem_Ico, mem_filter, mem_range]
      have := ha j
      omega
    rw [he, card_filter, sum_filter]
  unfold mixCount weight
  simp only [hcolumn, card_filter, decide_eq_true_eq]
  rw [sum_comm, Fin.sum_univ_eq_sum_range (fun i => if i < a ((π i).symm k) then 1 else 0)]
  apply sum_congr rfl
  intro i _
  have he (j : Fin r) : (if i < a j then (if π i j = k then 1 else 0) else 0) =
      if j = (π i).symm k then (if i < a j then 1 else 0) else 0 := by
    simp only [Equiv.eq_symm_apply]
    split_ifs <;> rfl
  simp [he]

def address (p r : ℕ) : Fin r × Fin (2*p) ≃ Fin (2*(p*r)) :=
  finProdFinEquiv.trans (finCongr (by ring))

def sign (p r : ℕ) (w : Fin (2*(p*r))) :=
  decide (((address p r).symm w).2.val < p)

def column (p r : ℕ) (x : Fin (2*(p*r)) → Bool) (k : Fin r) :=
  weight fun i : Fin (2*p) => x (address p r (k,i))

theorem column_sum (x : Fin (2*(p*r)) → Bool) :
    ∑ k, column p r x k = weight x := by
  unfold column weight
  simp only [card_filter]
  rw [← Equiv.sum_comp (address p r), Fintype.sum_prod_type]

def arrive (p : ℕ) (π : ℕ → Equiv.Perm (Fin r)) (x : Fin (2*(p*r)) → Bool) :=
  mixCount π (fun _ => 0) (column p r x)

theorem arrive_sum (π : ℕ → Equiv.Perm (Fin r)) (x : Fin (2*(p*r)) → Bool) :
    ∑ k, arrive p π x k = weight x := by rw [arrive, sum_mixCount, column_sum]

theorem arrive_le (π : ℕ → Equiv.Perm (Fin r)) (x : Fin (2*(p*r)) → Bool) (k : Fin r) :
    arrive p π x k ≤ 2*p :=
  Routing.mixCount_le_window _ _ _ (a := 0) (fun _ _ => by
    rw [zero_add,zero_add]; exact ⟨le_rfl, weight_le _⟩) k

def incoming (p : ℕ) (π : ℕ → Equiv.Perm (Fin r)) (k : Fin r) (i : Fin (2*p)) :
    Formula (Fin (2*(p*r))) :=
  (thresholdGate (2*p) (i.val+1)).rename (fun j => address p r ((π i.val).symm k, j))

def sort (p : ℕ) (π : ℕ → Equiv.Perm (Fin r)) (w : Fin (2*(p*r))) :
    Formula (Fin (2*(p*r))) :=
  let a := (address p r).symm w
  (thresholdGate (2*p) (a.2.val+1)).subst (incoming p π a.1)

def sorted (p r : ℕ) (a : Fin r → ℕ) (w : Fin (2*(p*r))) :=
  let j := (address p r).symm w
  decide (j.2.val < a j.1)

theorem eval_sort (π : ℕ → Equiv.Perm (Fin r)) (x : Fin (2*(p*r)) → Bool) :
    (fun w => (sort p π w).eval x) = sorted p r (arrive p π x) := by
  funext w
  let k := ((address p r).symm w).1
  have he : (fun i => (incoming p π k i).eval x) =
      fun i : Fin (2*p) => decide (i.val < column p r x ((π i.val).symm k)) := by
    funext i
    rw [incoming, eval_rename, eval_thresholdGate]
    rfl
  simp only [sort, eval_subst, eval_thresholdGate]
  rw [he, mixed_weight π (column p r x) (fun j => weight_le _)]
  rfl

theorem count_band (a b h : ℕ) (hb : b ≤ h) :
    (∑ i : Fin h, if a ≤ i.val ∧ i.val < b then 1 else 0) = b-a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then 1 else 0), sum_boole]
  have he : (range h).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_Ico, mem_range, mem_filter]
    omega
  rw [he, Nat.card_Ico, Nat.cast_id]

theorem low (a : Fin r → ℕ) (ha : ∀ k, a k ≤ 2*p) :
    lowOnes (sign p r) (sorted p r a) = ∑ k, (a k - p) := by
  rw [lowOnes, card_filter, ← Equiv.sum_comp (address p r), Fintype.sum_prod_type]
  simp only [sign, sorted, Equiv.symm_apply_apply, decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt]
  exact sum_congr rfl fun k _ => count_band _ _ _ (ha k)

theorem high (a : Fin r → ℕ) :
    highZeros (sign p r) (sorted p r a) = ∑ k, (p - a k) := by
  rw [highZeros, card_filter, ← Equiv.sum_comp (address p r), Fintype.sum_prod_type]
  simp only [sign, sorted, Equiv.symm_apply_apply, decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt, and_comm]
  exact sum_congr rfl fun _ _ => count_band _ _ _ (by omega)

theorem signed (π : ℕ → Equiv.Perm (Fin r)) (x : Fin (2*(p*r)) → Bool) :
    signedDiff (sign p r) (fun w => (sort p π w).eval x) = (weight x : ℤ) - ↑(p*r) := by
  rw [eval_sort, signedDiff, low _ (arrive_le π x), high, Nat.cast_sum, Nat.cast_sum,
    ← sum_sub_distrib]
  have he (k : Fin r) :
      ((arrive p π x k - p : ℕ) : ℤ) - ↑(p - arrive p π x k) = (arrive p π x k : ℤ) - p := by
    omega
  simp only [he, sum_sub_distrib, ← Nat.cast_sum, arrive_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]
  ring

end ExplicitMajority.Init
