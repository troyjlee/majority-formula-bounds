import ExplicitMajority.Digits.Digit
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Histograms of digit words

Manuscript, §8.2 "Two stopping rules". After `t` coordinates of a block have been processed, a
position carries a word of `t` output digits. The stopping rules only look at the word's
histogram `h` (how often each digit occurs):

* `numWords t h`, the number `N_h` of words of length `t` with histogram `h`, with the closed form
  `N_h · ∏_j h_j! = t!` (`numWords_mul_prod_factorial`) and the step identity
  `(h_j + 1) N_{h + e_j} = (t + 1) N_h` (`numWords_bump`);
* `histWeight d h = ∏_j d_j^{h_j}`, the moment weight `d_h` carried by each such word;
* `histC d t h = N_h / d_h`, the quantity `C_h` of the stopping rules;
* the multinomial bound `N_h ∏_j ψ_j^{h_j} ≤ (Σ_j ψ_j)^t` for `ψ ≥ 0`
  (`numWords_mul_prod_pow_le`), which is how the manuscript uses the pressure equations.
-/

namespace ExplicitMajority

variable {q : ℕ}

/-- How often each digit occurs in a word. -/
def hist {t : ℕ} (w : Fin t → Fin q) (j : Fin q) : ℕ :=
  (Finset.univ.filter fun i => w i = j).card

/-- One more occurrence of the digit `j`. -/
def bump (h : Fin q → ℕ) (j : Fin q) : Fin q → ℕ := Function.update h j (h j + 1)

/-- `N_h`: the number of words of length `t` with histogram `h`. -/
def numWords (t : ℕ) (h : Fin q → ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin t → Fin q => hist w = h).card

/-- `d_h = ∏_j d_j ^ h_j`, the moment weight of a word with histogram `h`. -/
def histWeight (d : Fin q → ℕ) (h : Fin q → ℕ) : ℕ := ∏ j, d j ^ h j

/-- `C_h = N_h / d_h`. -/
def histC (d : Fin q → ℕ) (t : ℕ) (h : Fin q → ℕ) : ℚ := (numWords t h : ℚ) / (histWeight d h : ℚ)

theorem hist_cons {t : ℕ} (j : Fin q) (w : Fin t → Fin q) :
    hist (Fin.cons j w : Fin (t + 1) → Fin q) = bump (hist w) j := by
  funext k
  simp only [hist, bump, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self]
    simp only [↓reduceIte]
    omega
  · rw [Function.update_of_ne hk]
    simp [Ne.symm hk, hist]

theorem sum_hist {t : ℕ} (w : Fin t → Fin q) : ∑ j, hist w j = t := by
  simp only [hist]
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.mpr (Finset.mem_univ (w i)))]
  simp

theorem sum_bump (h : Fin q → ℕ) (j : Fin q) : ∑ i, bump h j i = ∑ i, h i + 1 := by
  simp only [bump]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [Finset.sdiff_singleton_eq_erase]
  omega

theorem bump_eq_iff (g h : Fin q → ℕ) (j : Fin q) :
    bump g j = h ↔ 1 ≤ h j ∧ g = Function.update h j (h j - 1) := by
  constructor
  · rintro rfl
    simp only [bump, Function.update_self, le_add_iff_nonneg_left, zero_le, add_tsub_cancel_right,
      Function.update_idem, Function.update_eq_self, and_self]
  · rintro ⟨hj, rfl⟩
    simp only [bump, Function.update_self, Function.update_idem]
    rw [Nat.sub_add_cancel hj, Function.update_eq_self]

theorem numWords_zero (h : Fin q → ℕ) (hh : h = 0) : numWords 0 h = 1 := by
  subst hh
  have : (Finset.univ.filter fun w : Fin 0 → Fin q => hist w = 0) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro w _
    funext j
    simp [hist]
  rw [numWords, this, Finset.card_univ]
  simp

theorem numWords_succ (t : ℕ) (h : Fin q → ℕ) :
    numWords (t + 1) h =
      ∑ j, if 1 ≤ h j then numWords t (Function.update h j (h j - 1)) else 0 := by
  have key : numWords (t + 1) h =
      ∑ j, (Finset.univ.filter fun w : Fin t → Fin q => bump (hist w) j = h).card := by
    simp only [numWords, Finset.card_filter]
    rw [← (Fin.consEquiv fun _ : Fin (t + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
    simp only [show ∀ (a : Fin q) (v : Fin t → Fin q),
      (Fin.consEquiv fun _ : Fin (t + 1) => Fin q) (a, v) = Fin.cons a v from fun _ _ => rfl,
      hist_cons]
  rw [key]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bump_eq_iff]
  split_ifs with hj
  · simp only [hj, true_and]
    rfl
  · simp [hj]

theorem prod_update_eq {M : Type*} [CommMonoid M] (F : Fin q → ℕ → M) (h : Fin q → ℕ)
    (j : Fin q) (v : ℕ) :
    ∏ i, F i (Function.update h j v i) = F j v * ∏ i ∈ Finset.univ.erase j, F i (h i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem prod_factorial_update {h : Fin q → ℕ} {j : Fin q} (hj : 1 ≤ h j) :
    ∏ i, (h i).factorial = h j * ∏ i, (Function.update h j (h j - 1) i).factorial := by
  rw [prod_update_eq (fun _ n => n.factorial), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← mul_assoc, Nat.mul_factorial_pred (by omega)]

/-- **The multinomial closed form.** `N_h · ∏_j h_j! = t!` when `Σ_j h_j = t`. -/
theorem numWords_mul_prod_factorial :
    ∀ (t : ℕ) (h : Fin q → ℕ), ∑ j, h j = t → numWords t h * ∏ j, (h j).factorial = t.factorial
  | 0, h, hs => by
    have h0 : h = 0 := by
      funext j
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ j)
      simp only [Pi.zero_apply]
      omega
    rw [numWords_zero h h0, h0]
    simp
  | t + 1, h, hs => by
    rw [numWords_succ, Finset.sum_mul]
    have hterm : ∀ j, (if 1 ≤ h j then numWords t (Function.update h j (h j - 1)) else 0) *
        ∏ i, (h i).factorial = h j * t.factorial := by
      intro j
      split_ifs with hj
      · have hsum : ∑ i, Function.update h j (h j - 1) i = t := by
          rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
          have := Finset.add_sum_erase Finset.univ h (Finset.mem_univ j)
          omega
        rw [prod_factorial_update hj, mul_left_comm,
          numWords_mul_prod_factorial t _ hsum]
      · have : h j = 0 := by omega
        rw [this]
        simp
    simp only [hterm, ← Finset.sum_mul, hs, Nat.factorial_succ]

/-- **The step identity.** `(h_j + 1) N_{h + e_j} = (t + 1) N_h` when `Σ_j h_j = t`. -/
theorem numWords_bump (t : ℕ) (h : Fin q → ℕ) (hs : ∑ j, h j = t) (j : Fin q) :
    (h j + 1) * numWords (t + 1) (bump h j) = (t + 1) * numWords t h := by
  have h1 := numWords_mul_prod_factorial (t + 1) (bump h j) (by rw [sum_bump, hs])
  have h2 := numWords_mul_prod_factorial t h hs
  have hprod : ∏ i, (bump h j i).factorial = (h j + 1) * ∏ i, (h i).factorial := by
    have hb : 1 ≤ bump h j j := by simp [bump]
    rw [prod_factorial_update hb]
    simp only [bump, Function.update_self, add_tsub_cancel_right, Function.update_idem,
      Function.update_eq_self]
  have hpos : 0 < ∏ i, (h i).factorial :=
    Finset.prod_pos fun i _ => Nat.factorial_pos _
  rw [hprod, Nat.factorial_succ, ← h2] at h1
  have : (h j + 1) * numWords (t + 1) (bump h j) * ∏ i, (h i).factorial =
      (t + 1) * numWords t h * ∏ i, (h i).factorial := by
    calc (h j + 1) * numWords (t + 1) (bump h j) * ∏ i, (h i).factorial
        = numWords (t + 1) (bump h j) * ((h j + 1) * ∏ i, (h i).factorial) := by ring
      _ = (t + 1) * (numWords t h * ∏ i, (h i).factorial) := h1
      _ = (t + 1) * numWords t h * ∏ i, (h i).factorial := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos this

theorem one_le_numWords (t : ℕ) (h : Fin q → ℕ) (hs : ∑ j, h j = t) : 1 ≤ numWords t h := by
  have := numWords_mul_prod_factorial t h hs
  rcases Nat.eq_zero_or_pos (numWords t h) with h0 | h0
  · rw [h0, zero_mul] at this
    exact absurd this.symm (Nat.factorial_ne_zero t)
  · exact h0

theorem numWords_le_bump (t : ℕ) (h : Fin q → ℕ) (hs : ∑ j, h j = t) (j : Fin q) :
    numWords t h ≤ numWords (t + 1) (bump h j) := by
  have key := numWords_bump t h hs j
  have hj : h j ≤ t := hs ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ j)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos t)
  rw [← key]
  exact Nat.mul_le_mul_right _ (by omega)

theorem numWords_bump_le (t : ℕ) (h : Fin q → ℕ) (hs : ∑ j, h j = t) (j : Fin q) :
    numWords (t + 1) (bump h j) ≤ (t + 1) * numWords t h := by
  have := numWords_bump t h hs j
  calc numWords (t + 1) (bump h j) ≤ (h j + 1) * numWords (t + 1) (bump h j) :=
        Nat.le_mul_of_pos_left _ (by omega)
    _ = (t + 1) * numWords t h := this

theorem histWeight_bump (d : Fin q → ℕ) (h : Fin q → ℕ) (j : Fin q) :
    histWeight d (bump h j) = histWeight d h * d j := by
  simp only [histWeight, bump]
  rw [prod_update_eq (fun i n => d i ^ n), ← Finset.mul_prod_erase _ (fun i => d i ^ h i)
    (Finset.mem_univ j), pow_succ]
  ring

theorem histWeight_pos {d : Fin q → ℕ} (hd : ∀ j, 1 ≤ d j) (h : Fin q → ℕ) :
    0 < histWeight d h :=
  Finset.prod_pos fun j _ => Nat.pow_pos (by have := hd j; omega)

theorem histC_bump_le {d : Fin q → ℕ} (hd : ∀ j, 1 ≤ d j) (t : ℕ) (h : Fin q → ℕ)
    (hs : ∑ j, h j = t) (j : Fin q) :
    histC d (t + 1) (bump h j) ≤ (t + 1) * histC d t h := by
  have hW := histWeight_pos hd h
  have hdj := hd j
  simp only [histC, histWeight_bump]
  have h1 : (numWords (t + 1) (bump h j) : ℚ) ≤ (t + 1) * numWords t h := by
    exact_mod_cast numWords_bump_le t h hs j
  have h2 : (1 : ℚ) ≤ d j := by exact_mod_cast hdj
  have hW' : (0 : ℚ) < histWeight d h := by exact_mod_cast hW
  rw [Nat.cast_mul]
  calc (numWords (t + 1) (bump h j) : ℚ) / ((histWeight d h : ℚ) * d j)
      ≤ (numWords (t + 1) (bump h j) : ℚ) / histWeight d h :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hW' (le_mul_of_one_le_right hW'.le h2)
    _ ≤ (t + 1) * numWords t h / histWeight d h := div_le_div_of_nonneg_right h1 hW'.le
    _ = (t + 1) * ((numWords t h : ℚ) / histWeight d h) := by ring

theorem histC_bump_ge {d : Fin q → ℕ} (hd : ∀ j, 1 ≤ d j) (t : ℕ) (h : Fin q → ℕ)
    (hs : ∑ j, h j = t) (j : Fin q) :
    histC d t h / d j ≤ histC d (t + 1) (bump h j) := by
  have hW := histWeight_pos hd h
  have hdj := hd j
  simp only [histC, histWeight_bump]
  rw [div_div, Nat.cast_mul]
  have h1 : (numWords t h : ℚ) ≤ numWords (t + 1) (bump h j) := by
    exact_mod_cast numWords_le_bump t h hs j
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem prod_comp_eq_prod_pow_hist {M : Type*} [CommMonoid M] {t : ℕ} (ψ : Fin q → M)
    (w : Fin t → Fin q) : ∏ i, ψ (w i) = ∏ j, ψ j ^ hist w j := by
  rw [Finset.prod_comp]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  have : hist w j = 0 := by
    simp only [hist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  simp only [hist] at this
  rw [this, pow_zero]

/-- **The multinomial bound.** One term of the expansion of `(Σ_j ψ_j)^t`. -/
theorem numWords_mul_prod_pow_le (t : ℕ) (h : Fin q → ℕ) (ψ : Fin q → ℝ) (hψ : ∀ j, 0 ≤ ψ j) :
    (numWords t h : ℝ) * ∏ j, ψ j ^ h j ≤ (∑ j, ψ j) ^ t := by
  have hexp : (∑ j, ψ j) ^ t = ∑ w : Fin t → Fin q, ∏ j, ψ j ^ hist w j := by
    rw [← Fin.prod_const t (∑ j, ψ j), Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun w _ => prod_comp_eq_prod_pow_hist ψ w
  rw [hexp, numWords, ← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _w ∈ Finset.univ.filter (fun w : Fin t → Fin q => hist w = h), ∏ j, ψ j ^ h j
      = ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin q => hist w = h), ∏ j, ψ j ^ hist w j :=
        Finset.sum_congr rfl fun w hw => by
          rw [(Finset.mem_filter.mp hw).2]
    _ ≤ ∑ w : Fin t → Fin q, ∏ j, ψ j ^ hist w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
          Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

end ExplicitMajority
