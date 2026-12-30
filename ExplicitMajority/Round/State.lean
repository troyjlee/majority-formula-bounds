import ExplicitMajority.Init.Wiring

/-!
# A fixed ordered state for the round lemma

At time zero the order is that of the two sorts. Thereafter the center and
complete side levels are contiguous, with one low and one high slot in each
pair. Each round grows the number of levels by the period of the side widths.
-/

namespace ExplicitMajority.Round

open Global Global.Scale Side Finset

def levels (l t : ℕ) := block l*t

def size (l r : ℕ) : ℕ → ℕ
  | 0 => 2*(P₀ l*r)
  | t+1 => slots l r (levels l (t+1))

def high (l r : ℕ) : (t : ℕ) → Fin (size l r t) → Bool
  | 0 => Init.sign (P₀ l) r
  | _+1 => fun w => decide (w.val%2 = 0)

def keep (l r t : ℕ) := slots l r (min (levels l t) (2*depth l))

theorem size_eq (l r t : ℕ) : size l r t = slots l r (levels l t) := by
  cases t with
  | zero => simp [size, slots, levels]; ring
  | succ => rfl

theorem slots_mono (l r : ℕ) : Monotone (slots l r) := by
  intro i j hij
  unfold slots
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono hij))) _)

theorem keep_le (l r t : ℕ) : keep l r t ≤ size l r t := by
  rw [size_eq]
  exact slots_mono l r (min_le_left _ _)

private theorem count_prefix (k n : ℕ) (h : k ≤ n) (f : ℕ → Bool) (b : Bool) :
    (univ.filter fun w : Fin n => w.val < k ∧ f w.val = b).card =
      ∑ i ∈ range k, if f i = b then 1 else 0 := by
  have he : (range n).filter (fun i => i < k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k ∧ f i = b then 1 else 0),
    ← he, sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem even_pairs (m : ℕ) (b : Bool) :
    (∑ i ∈ range (2*m), if decide (i%2 = 0) = b then 1 else 0) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
    cases b <;> simp [show (2*m+1)%2 = 1 by omega]

theorem balanced (l r t : ℕ) :
    (univ.filter fun w => w.val < keep l r t ∧ high l r t w = true).card =
    (univ.filter fun w => w.val < keep l r t ∧ high l r t w = false).card := by
  cases t with
  | zero =>
    have hk : keep l r 0 = 2*(P₀ l*r) := by simp [keep, levels, slots]; ring
    rw [hk]
    change (univ.filter fun w : Fin (2*(P₀ l*r)) =>
      w.val < 2*(P₀ l*r) ∧ Init.sign _ _ w = true).card =
      (univ.filter fun w : Fin (2*(P₀ l*r)) => w.val < 2*(P₀ l*r) ∧ Init.sign _ _ w = false).card
    rw [card_filter, card_filter, ← Equiv.sum_comp (Init.address (P₀ l) r),
      ← Equiv.sum_comp (Init.address (P₀ l) r) (fun w => if w.val < 2*(P₀ l*r) ∧
        Init.sign (P₀ l) r w = false then 1 else 0), Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    simp only [Fin.isLt, true_and, Init.sign, Equiv.symm_apply_apply, decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt]
    have h1 := Init.count_band 0 (P₀ l) (2*P₀ l) (by omega)
    have h2 := Init.count_band (P₀ l) (2*P₀ l) (2*P₀ l) le_rfl
    simp only [Nat.zero_le, Fin.isLt, true_and, and_true, Nat.sub_zero] at h1 h2
    rw [h1,h2]; omega
  | succ t =>
    have hk : ∃ m, keep l r (t+1) = 2*m := by unfold keep slots; rw [mul_assoc]; exact ⟨_,rfl⟩
    obtain ⟨m,hm⟩ := hk
    have key (b : Bool) :
        (univ.filter fun w => w.val < keep l r (t+1) ∧ high l r (t+1) w = b).card = m := by
      rw [high, count_prefix _ _ (keep_le _ _ _) (fun i => decide (i%2 = 0)), hm]
      exact even_pairs m b
    exact (key true).trans (key false).symm

end ExplicitMajority.Round
