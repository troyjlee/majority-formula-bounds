import MajorityLower.Basic

/-! The two boundary layers and exponential weights on the cube. -/
open Finset ExplicitMajority
namespace MajorityLower
noncomputable section
variable {n : ℕ}

theorem wt_flip (x : Cube n) (i : Fin n) :
    weight (flip x i) + (if x i then 1 else 0) =
      weight x + (if x i then 0 else 1) := by
  simp only [weight, card_filter]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => if x j = true then 1 else 0)
       (mem_univ i)]
  have s : (∑ j ∈ univ.erase i, if flip x i j = true then 1 else 0 : ℕ) =
      ∑ j ∈ univ.erase i, if x j = true then 1 else 0 :=
    sum_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
  rw [s, flip_self]
  cases x i <;> simp <;> omega

def dist (k j : ℕ) := k-j + (j-(k+1))
def tilt (k : ℕ) (x : Cube n) := (rho⁻¹) ^ dist k (weight x)

theorem tilt_good (k : ℕ) : Good (tilt k : Cube n → ℝ) := by
  have h := rho_pos
  constructor
  · intro x; unfold tilt; positivity
  · intro x i
    have e := wt_flip x i
    have d : dist k (weight (flip x i)) ≤ dist k (weight x) + 1 := by
      unfold dist; split_ifs at e <;> omega
    dsimp [tilt]
    rw [← div_le_iff₀' h, div_eq_mul_inv, ← pow_succ]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ rho_one) d

def maj (k : ℕ) : Fn n := fun x => decide (k + 1 ≤ weight x)

theorem maj_lower (k : ℕ) (x : Cube n) (hw : weight x = k) :
    deg (maj k) x = ((n-k : ℕ) : ℝ) := by
  have s : piv (maj k) x = (univ.filter fun i => x i = true)ᶜ := by
    ext i
    have e := wt_flip x i
    cases hi : x i <;> simp [piv, maj, hi, hw] <;> simp [hi, hw] at e <;> omega
  unfold deg; rw [s, card_compl, Fintype.card_fin, ← hw]; rfl

theorem maj_upper (k : ℕ) (x : Cube n) (hw : weight x = k+1) :
    deg (maj k) x = ((k+1 : ℕ) : ℝ) := by
  have s : piv (maj k) x = univ.filter fun i => x i = true := by
    ext i
    have e := wt_flip x i
    cases hi : x i <;> simp [piv, maj, hi, hw] <;> simp [hi, hw] at e <;> omega
  unfold deg; rw [s]; exact congrArg Nat.cast hw

theorem layer_card (n j : ℕ) :
    (univ.filter fun x : Cube n => weight x = j).card = n.choose j := by
  have aux : (univ.powersetCard j : Finset (Finset (Fin n))).card = n.choose j := by simp [card_powersetCard]
  rw [← aux]
  apply card_bij' (fun (x : Cube n) _ => univ.filter fun i => x i = true)
    (fun s _ i => decide (i ∈ s))
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  · intro s hs
    have e : (univ.filter fun i => decide (i ∈ s) = true) = s := by ext; simp
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩; simp only [weight, e]
    exact (mem_powersetCard.mp hs).2
  · intro x _; funext i; simp
  · intro s _; ext i; simp

theorem by_layers (f : Cube n → ℝ) :
    ∑ x, f x = ∑ j ∈ range (n+1), ∑ x : Cube n with weight x = j, f x := by
  symm
  apply sum_fiberwise_of_maps_to
  intro x _
  have h : weight x ≤ n := by
    simpa [weight] using (card_filter_le univ (fun i => x i = true))
  exact mem_range.mpr (by omega)

theorem choose_inc {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem geom_le (m : ℕ) : ∑ i ∈ range m, (rho⁻¹)^i ≤ (60001 : ℝ) := by
  have hx : 0 ≤ (rho⁻¹)^m := pow_nonneg (inv_nonneg.mpr rho_pos.le) _
  have e := geom_sum_mul (rho⁻¹) m
  norm_num [rho] at e ⊢
  have hh : 0 ≤ ((60000:ℝ) / 60001)^m := by positivity
  linarith

theorem tilt_sum {k : ℕ} (hk : k < n) (h₀ : k ≤ n/2) (h₁ : n-(k+1) ≤ n/2) :
    ∑ x : Cube n, tilt k x ≤
      60001 * ((n.choose k : ℝ) + n.choose (k+1)) := by
  rw [by_layers]
  let L (j : ℕ) := ∑ x : Cube n with weight x = j, tilt k x
  have el (j : ℕ) : L j = (n.choose j : ℝ) * (rho⁻¹)^dist k j := by
    unfold L
    rw [← layer_card, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    rw [tilt, (mem_filter.mp hx).2]
  have low : ∑ i ∈ range (k+1), L i ≤ 60001 * (n.choose k : ℝ) := by
    rw [← sum_range_reflect]
    calc
      _ ≤ ∑ i ∈ range (k+1), (rho⁻¹)^i * (n.choose k : ℝ) := by
        apply sum_le_sum
        intro i hi
        have hh := mem_range.mp hi
        rw [el, show dist k (k+1-1-i) = i by unfold dist; omega, mul_comm]
        have hz := rho_pos
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast choose_inc (by omega) h₀)
          (by positivity)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (geom_le _) (by positivity)
  have high : ∑ i ∈ range (n-k), L (k+1+i) ≤ 60001 * (n.choose (k+1) : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range (n-k), (rho⁻¹)^i * (n.choose (k+1) : ℝ) := by
        apply sum_le_sum
        intro i hi
        have hh := mem_range.mp hi
        rw [el, show dist k (k+1+i) = i by unfold dist; omega, mul_comm]
        have hz := rho_pos
        have hc : n.choose (k+1+i) ≤ n.choose (k+1) := by
          rw [← Nat.choose_symm (show k+1+i ≤ n by omega), ← Nat.choose_symm (show k+1 ≤ n by omega)]
          exact choose_inc (by omega) h₁
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (geom_le _) (by positivity)
  change ∑ j ∈ range (n+1), L j ≤ _
  rw [show n+1=k+1+(n-k) by omega, sum_range_add, mul_add]
  exact add_le_add low high

theorem tilt_moment {k : ℕ} (hk : k < n) (h₀ : k ≤ n/2) (h₁ : n-(k+1) ≤ n/2) :
    ((n.choose k : ℝ) + n.choose (k+1)) * ((n:ℝ)/2)^q ≤
      moment (tilt k : Cube n → ℝ) (maj k) := by
  let M := ((n:ℝ)/2)^q
  let F (x : Cube n) := tilt k x * deg (maj k) x ^ q
  have L (j : ℕ) (hj : j = k ∨ j = k+1) :
      (n.choose j : ℝ) * M ≤ ∑ x : Cube n with weight x = j, F x := by
    rw [← layer_card, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have hw := (mem_filter.mp hx).2
    dsimp only [F, M]
    have ht : tilt k x = 1 := by rw [tilt, show dist k (weight x) = 0 by unfold dist; omega, pow_zero]
    rw [ht, one_mul]
    apply Real.rpow_le_rpow (by positivity) _ q_pos.le
    rcases hj with rfl | rfl
    · rw [maj_lower _ _ hw, div_le_iff₀ (by norm_num)]
      exact_mod_cast (show n ≤ (n-j)*2 by omega)
    · rw [maj_upper _ _ hw, div_le_iff₀ (by norm_num)]
      exact_mod_cast (show n ≤ (k+1)*2 by omega)
  have sub : ({k,k+1} : Finset ℕ) ⊆ range (n+1) := by
    intro j hj; simp at hj ⊢; omega
  rw [add_mul, moment, by_layers]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun j => ∑ x with weight x = j, F x)
    sub (fun j _ _ => sum_nonneg fun x _ =>
      mul_nonneg ((tilt_good k).pos x).le (Real.rpow_nonneg (deg_nn _ _) _)))
  rw [sum_pair (by omega : k ≠ k+1)]
  exact add_le_add (L k (.inl rfl)) (L (k+1) (.inr rfl))

theorem bound_of_andLaw {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/50) (gate : AndLaw n θ)
    {k : ℕ} (hk : k < n) (h₀ : k ≤ n/2) (h₁ : n-(k+1) ≤ n/2)
    (F : Formula (Fin n)) (he : ∀ x, F.eval x = decide (k+1 ≤ weight x)) :
    ((n:ℝ)/2)^q / 61000 ≤ (F.leaves : ℝ) := by
  have e : value F = maj k := funext he
  have h := score_le_leaves ht gate (μ := tilt k) (tilt_good _) F
  rw [e] at h
  have u := (score_ge ht (tilt_good _) _).trans h
  have v := (mul_le_mul_of_nonneg_left (tilt_moment hk h₀ h₁)
    (by linarith : 0 ≤ 1-θ/2)).trans u
  have l := v.trans (mul_le_mul_of_nonneg_left (tilt_sum hk h₀ h₁) (Nat.cast_nonneg _))
  let s : ℝ := (n.choose k : ℝ) + n.choose (k+1)
  have hs : 0 < s := add_pos_of_pos_of_nonneg (by exact_mod_cast Nat.choose_pos hk.le)
    (Nat.cast_nonneg _)
  have m := mul_le_mul_of_nonneg_right (by linarith : (60001:ℝ)/61000 ≤ 1-θ/2)
    (mul_nonneg hs.le (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)/2) q))
  apply le_of_mul_le_mul_left _ (show 0 < 60001*s by positivity)
  dsimp only [s] at *
  linarith only [m,l]
end
end MajorityLower
