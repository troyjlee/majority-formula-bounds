import ExplicitMajority.Pool.SidePrice

/-!
# The exponent paid by the side forests

The extra integer factor 2^⌈l^(2/3)⌉ is absorbed in any positive
slack in the D exponent. The bound is uniform over all side levels.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Side Filter

theorem cube_small (k : ℕ) (hk : 0 < k) :
    ∀ᶠ l : ℕ in atTop, k * (cube l + 1) ≤ l := by
  filter_upwards [eventually_ge_atTop ((2*k)^3), eventually_ge_atTop (4*k)] with l hl hl'
  have hc : cube l ≤ l/(2*k)+1 := by
    apply Nat.find_min'
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*k)^3)
    calc
      _ ≤ l*l^2 := Nat.mul_le_mul_right _ hl
      _ = l^3 := by ring
      _ ≤ (2*k*(l/(2*k)+1))^3 := by
        apply Nat.pow_le_pow_left
        rw [mul_add, mul_one]
        have := Nat.div_add_mod l (2*k)
        have := Nat.mod_lt l (by positivity : 0 < 2*k)
        omega
      _ = _ := mul_pow _ _ _
  have hh := Nat.mul_le_mul_left k hc
  have hu := Nat.mul_div_le l (2*k)
  rw [mul_assoc] at hu
  rw [mul_add, mul_one] at hh ⊢
  omega

theorem cube_rate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (cube l:ℝ)+1 ≤ (l:ℝ)*ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  filter_upwards [cube_small k (by exact_mod_cast hp)] with l hl
  have hb : (k:ℝ)*((cube l:ℝ)+1) ≤ l := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ hp
  rw [div_lt_iff₀ he] at hk
  linarith only [hb, mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (α := ℝ) l)]

theorem K_exponent {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (K l:ℝ) ≤ (D l:ℝ)^(2-2*v+ε) := by
  filter_upwards [cube_rate he] with l hl
  have hu := Nat.lt_floor_add_one ((l:ℝ)*(2*v))
  rw [← u_eq] at hu
  have h : ((mBits l - q l:ℕ):ℝ) ≤ (l:ℝ)*(2-2*v+ε) := by
    refine le_trans (Nat.cast_le.mpr (Nat.sub_le (mBits l) (q l))) ?_
    have ht : u l ≤ 2*l := by have := u_bounds l; omega
    rw [mBits, Nat.cast_add, Nat.cast_sub ht]
    push_cast
    linarith
  have hd : (2:ℝ)^l ≤ D l := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right l (root l))
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hd
    (by linarith [v_bounds.2] : 0 ≤ 2-2*v+ε))
  rw [K, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

set_option maxHeartbeats 550000 in
private theorem price_aux (C g : ℝ) (hg : 0 < g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, C * (K l:ℝ)^g * (T l:ℝ)^3 ≤ (D l:ℝ)^((2-2*v)*g+ε) := by
  have ht : Tendsto (fun l => (T l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun a => by
      filter_upwards [eventually_ge_atTop a] with l hl
      exact hl.trans (le_trans (Nat.le_add_right l 2) (base_le l)))
  filter_upwards [ht.eventually (eventually_ge_atTop C),
    K_exponent (by positivity : 0 < ε/(2*g)),
    loss_subpower 4 0 (by positivity : 0 < ε/2)] with l hc hk hp
  simp only [pow_zero, mul_one] at hp
  have hd : 0 < (D l:ℝ) := lt_of_lt_of_le zero_lt_one (one_le_D l)
  have hkp : 0 ≤ (K l:ℝ)^g := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ (T l:ℝ) * (K l:ℝ)^g * (T l:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hkp) (by positivity)
    _ = (K l:ℝ)^g * (T l:ℝ)^4 := by ring
    _ ≤ ((D l:ℝ)^(2-2*v+ε/(2*g)))^g * (D l:ℝ)^(ε/2) :=
      mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hk hg.le) hp
        (by positivity) (Real.rpow_nonneg (Real.rpow_nonneg hd.le _) _)
    _ = _ := by
      rw [← Real.rpow_mul hd.le, ← Real.rpow_add hd]
      congr 1
      field_simp
      ring

theorem price_exponent (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, C * (K l:ℝ)^γ * (T l:ℝ)^3 ≤ (D l:ℝ)^(preCopy+ε) :=
  price_aux C γ (by linarith [Valiant.gamma_sub_two_pos]) he

theorem side_cost_exponent {ε : ℝ} (he : 0 < ε) : ∀ᶠ l : ℕ in atTop,
    ∀ {α : Type} {r i : ℕ} (G : Graphs) (L : Layer (Formula α) (width l r i))
      (b : Bool) (c : α → ℕ),
    (∑ k, ((value (Formula.charge c) (sideForest G L b c k):ℕ):ℝ)) ≤
      (D l:ℝ)^(preCopy+ε) * (L.cost (Formula.charge c):ℕ) := by
  obtain ⟨C,_,h⟩ := side_price
  filter_upwards [price_exponent C he, eventually_ge_atTop 4096] with l hp hl
  intro α r i G L b c
  exact (h hl G L b c).trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))

end ExplicitMajority.Pool
