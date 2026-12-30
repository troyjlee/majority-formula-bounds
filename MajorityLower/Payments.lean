import MajorityLower.Basic

/-! Local transfers. The split of the bottom excess is symmetric.
The decimal coefficients are fixed rationals, with α rounded down. -/
open Finset
namespace MajorityLower
noncomputable section

def w : ℝ := 26/100
def al : ℝ := 191282965/100000000
def lam : ℝ := 124/1000
def δ : ℝ := 291/1000
def u : ℝ := 155319/10000000
def θ : ℝ := (1-w)*u

theorem θ_nn : 0 ≤ θ := by norm_num [θ, w, u]
theorem θ_le : θ ≤ 1/50 := by norm_num [θ, w, u]
theorem w_nn : 0 ≤ w := by norm_num [w]
theorem al_nn : 0 ≤ al := by norm_num [al]
theorem lam_nn : 0 ≤ lam := by norm_num [lam]
theorem δ_nn : 0 ≤ δ := by norm_num [δ]
theorem w_le : 0 ≤ 1-w := by norm_num [w]
theorem u_le : 0 ≤ 1-u := by norm_num [u]
theorem θ_le' : 0 ≤ 1-2*θ := by linarith [θ_le]

def extra (x y : ℝ) := (1-w)/2 * ((x-y)*(x^p-y^p)/(x*y))
def feed (x y : ℝ) := x * (x^r + extra x y)
def share (d x y : ℝ) := (1-w)*((1-u)*d^p/x+x^r) + w*al*d^r + extra x y
def offer (d x : ℝ) := d^(r-1) * max (lam - δ*(x/d)^p) 0
def gain (A H x : ℝ) := max ((min H x)^p - A^p) 0
def budget (X Y : ℝ) := (1-2*θ)*(max X Y)^p

theorem extra_symm (x y : ℝ) : extra x y = extra y x := by
  unfold extra; rw [mul_comm y x, show (y-x)*(y^p-x^p) = (x-y)*(x^p-y^p) by ring]

theorem extra_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ extra x y := by
  apply mul_nonneg (div_nonneg w_le (by norm_num))
  apply div_nonneg _ (mul_nonneg hx hy)
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.rpow_le_rpow hx h p_pos.le))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.rpow_le_rpow hy h p_pos.le))

theorem feed_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ feed x y :=
  mul_nonneg hx (add_nonneg (Real.rpow_nonneg hx _) (extra_nn hx hy))

theorem share_nn {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ share d x y := by
  unfold share
  have := w_nn
  have := al_nn
  have := w_le
  have := u_le
  exact add_nonneg (by positivity) (extra_nn hx hy)

theorem offer_nn {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : 0 ≤ offer d x :=
  mul_nonneg (Real.rpow_nonneg hd _) (le_max_right _ _)

theorem budget_nn {X Y : ℝ} (hX : 0 ≤ X) : 0 ≤ budget X Y :=
  mul_nonneg θ_le' (Real.rpow_nonneg (hX.trans (le_max_left _ _)) _)

theorem powp {d : ℝ} (hd : 0 ≤ d) : d ^ p = d ^ r * d := by
  rw [p_eq, Real.rpow_add_of_nonneg hd r_pos.le zero_le_one, Real.rpow_one]

theorem feed_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y*feed x y + x*feed y x ≤ x^q+y^q := by
  rcases hx.eq_or_lt with h|hx
  · subst x; simp [feed, Real.zero_rpow q_pos.ne', Real.rpow_nonneg hy q]
  rcases hy.eq_or_lt with h|hy
  · subst y; simp [feed, Real.zero_rpow q_pos.ne', Real.rpow_nonneg hx.le q]
  rw [feed, feed, extra_symm y x, powq hx.le, powq hy.le]
  have ex : 0 ≤ w * ((x-y)*(x^p-y^p)) := by
    apply mul_nonneg w_nn
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.rpow_le_rpow hx.le h p_pos.le))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.rpow_le_rpow hy.le h p_pos.le))
  have e : x*y*(2*extra x y) = (1-w)*((x-y)*(x^p-y^p)) := by
    unfold extra; field_simp
  rw [powp hx.le, powp hy.le] at e ex ⊢
  linarith only [e, ex]

theorem bottom_cost {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    y*feed x y + x*feed y x + c*budget (x+c) (y+c) +
      θ*(2*c*(max (x+c) (y+c))^p) ≤ (x+c)^q + (y+c)^q - c^q := by
  have grow (a : ℝ) (ha : 0 ≤ a) :
      a^q+c*(a+c)^p ≤ (a+c)^q := by
    rw [powq ha, powq (add_nonneg ha hc)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha (le_add_of_nonneg_right hc) p_pos.le) ha]
  have small (a : ℝ) (ha : 0 ≤ a) : a^q+c^q ≤ (a+c)^q := by
    apply le_trans _ (grow a ha)
    rw [powq hc, mul_comm c]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hc (le_add_of_nonneg_left ha) p_pos.le) hc) _
  unfold budget
  rcases le_total (x+c) (y+c) with h|h
  · rw [max_eq_right h]; linarith only [feed_cost hx hy, small x hx, grow y hy]
  · rw [max_eq_left h]; linarith only [feed_cost hx hy, grow x hx, small y hy]

/-- A univariate reserve inequality, written in the original scale of the side. -/
def PoolLaw : Prop :=
  ∀ {ι : Type} (s : Finset ι) (X : ι → ℝ), (∀ i ∈ s, 0 ≤ X i) →
    let d := (s.card : ℝ)
    ∑ i ∈ s, X i * (∑ j ∈ s, offer d (X j)) ≤
      ∑ i ∈ s, w*(d^p + (X i)^p - al*d^r*X i)

/-- A single real inequality suffices for each ordinary square. -/
def SquareLaw : Prop :=
  ∀ a b c x y : ℝ, 0 < a → 0 < b → 0 ≤ c → 0 < x → 0 < y →
    let A := a+c
    let B := b+c
    let H := a+b+c
    rho^2 * (H^q-A^q-B^q) ≤
      a*b * (share B x y + share A y x + θ * (gain A H x / b + gain B H y / a) +
        if A ≤ 3*B ∧ B ≤ 3*A then lam*c*(B^(r-1)+A^(r-1)) else 0)

theorem side_cost (law : PoolLaw) {ι : Type} (s : Finset ι) (X Y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ X i) (_hy : ∀ i ∈ s, 0 ≤ Y i) :
    let d := (s.card : ℝ)
    ∑ i ∈ s, X i * (share d (X i) (Y i) + ∑ j ∈ s, offer d (X j)) ≤
      (1-θ)*d^q + ∑ i ∈ s, feed (X i) (Y i) := by
  intro d
  have hd : 0 ≤ d := by unfold d; positivity
  simp only [mul_add, sum_add_distrib]
  apply (add_le_add le_rfl (law s X hx)).trans
  rw [← sum_add_distrib, powq hd, ← mul_assoc, mul_comm _ d, ← nsmul_eq_mul, ← sum_const,
      ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  unfold feed share θ
  rw [powp (hx i hi)]
  rcases (hx i hi).eq_or_lt with z|z
  · rw [← z]; nlinarith [mul_nonneg (mul_nonneg w_le (Real.rpow_nonneg hd p)) u_le]
  · apply le_of_eq; field_simp; ring

theorem diff_pow {d B : ℝ} (hb : 0 < B) (hd : B ≤ d) :
    B*(B^(r-1)-d^(r-1)) ≤ d^r-B^r := by
  have h := hb.trans_le hd
  have h₁ : 1 ≤ d/B := (one_le_div hb).mpr hd
  have le := Real.rpow_le_rpow_of_exponent_le h₁ (show 1-r ≤ r by norm_num [r])
  rw [Real.div_rpow h.le hb.le, Real.div_rpow h.le hb.le,
      Real.rpow_sub h, Real.rpow_sub hb, Real.rpow_one, Real.rpow_one] at le
  have hb' := Real.rpow_pos_of_pos hb r
  have hd' := Real.rpow_pos_of_pos h r
  have h₂ : d * (B^r)^2 ≤ B * (d^r)^2 := by field_simp at le; linarith
  rw [Real.rpow_sub_one hb.ne', Real.rpow_sub_one h.ne']
  field_simp
  apply le_of_mul_le_mul_left _ hd'
  linarith only [h₂, mul_nonneg h.le (sq_nonneg (d^r - B^r))]

theorem offer_ge {x z d B : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) (hb : 0 < B) (hd : B ≤ d) :
    lam*d^(r-1) ≤ offer d x + δ*z^p/B^2 := by
  have h := hb.trans_le hd
  have ha := Real.rpow_pos_of_pos h p
  have hh : d^(r-1) * (x/d)^p = x^p / d^2 := by
    rw [Real.div_rpow hx h.le, show r-1 = p - ↑(2:ℕ) by rw [p_eq]; push_cast; ring,
        Real.rpow_sub h, Real.rpow_natCast]
    field_simp
  have hle : x^p/d^2 ≤ z^p/B^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact mul_le_mul (Real.rpow_le_rpow hx hz p_pos.le) (pow_le_pow_left₀ hb.le hd _)
      (sq_nonneg _) (Real.rpow_nonneg (hx.trans hz) _)
  have hm := mul_le_mul_of_nonneg_left (le_max_left (lam-δ*(x/d)^p) 0)
    (Real.rpow_nonneg h.le (r-1))
  unfold offer
  rw [mul_div_assoc]
  linarith only [hm, mul_le_mul_of_nonneg_left (hh.trans_le hle) δ_nn]

theorem shared_gain {ι : Type} {s t : Finset ι} (sub : t ⊆ s)
    {X Z : ι → ℝ} (hx : ∀ j ∈ t, 0 ≤ X j) (hz : ∀ j ∈ t, X j ≤ Z j)
    {d B x y : ℝ} (hb : 0 < B) (hd : B ≤ d) (hc : (t.card : ℝ) ≤ B)
    (xx : 0 < x) :
    share B x y + lam * t.card * B^(r-1) ≤
      share d x y + ∑ j ∈ s, offer d (X j) + ∑ j ∈ t, δ*(Z j)^p/B^2 := by
  have h := hb.trans_le hd
  have he : B^(r-1) ≥ d^(r-1) := by
    rw [show r-1 = -(1-r) by ring, Real.rpow_neg hb.le, Real.rpow_neg h.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hb _) (Real.rpow_le_rpow hb.le hd
      (show 0 ≤ 1-r by norm_num [r]))

  have h₁ : lam * t.card * (B^(r-1)-d^(r-1)) ≤ w*al*(d^r-B^r) := by
    rw [mul_assoc]
    exact mul_le_mul (by norm_num [lam,w,al])
      ((mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr he)).trans (diff_pow hb hd))
      (by exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he)) (mul_nonneg w_nn al_nn)
  have h₂ : ∑ _j ∈ t, lam*d^(r-1) ≤
      (∑ j ∈ s, offer d (X j)) + ∑ j ∈ t, δ*(Z j)^p/B^2 := by
    apply le_trans _ (add_le_add (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => offer_nn h.le _)) le_rfl)
    rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => offer_ge (hx j hj) (hz j hj) hb hd
  rw [sum_const, nsmul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hd p_pos.le)
      u_le) xx.le) w_le
  unfold share
  linarith only [h₁,h₂,h₃]

theorem share_mono {d B x : ℝ} (hb : 0 ≤ B) (hd : B ≤ d) (hx : 0 ≤ x) (y : ℝ) :
    share B x y ≤ share d x y := by
  have h₁ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hd p_pos.le)
      u_le) hx) w_le
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hd r_pos.le) (mul_nonneg w_nn al_nn)
  unfold share
  linarith only [h₁,h₂]

theorem shared_budget {a b A B X Y : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) (pa : 0 < A) (pb : 0 < B)
    (h : A ≤ 3*B ∧ B ≤ 3*A) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    a*b*(δ*X^p/B^2 + δ*Y^p/A^2) ≤ budget X Y := by
  have ratio : A*B*(δ/B^2 + δ/A^2) ≤ 1-2*θ := by
    have hh := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
    norm_num [δ,θ,w,u]
    field_simp
    nlinarith [mul_pos pa pb]
  have hz := Real.rpow_nonneg (le_max_of_le_left hX : 0 ≤ max X Y) p
  have xx := Real.rpow_le_rpow hX (le_max_left X Y) p_pos.le
  have yy := Real.rpow_le_rpow hY (le_max_right X Y) p_pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ratio hz)
  rw [mul_assoc (A*B), add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have := δ_nn
  exact mul_le_mul (mul_le_mul hA hB hb pa.le)
    (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xx δ_nn) (sq_nonneg _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left yy δ_nn) (sq_nonneg _)))
    (by positivity) (by positivity)
end
end MajorityLower
