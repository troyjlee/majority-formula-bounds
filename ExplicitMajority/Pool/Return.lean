import ExplicitMajority.Pool.Reserve
import ExplicitMajority.Pool.Copy

/-!
# Restoring the central charge after copying

For each returned type assume the manuscript's product estimate on its list
count and mark count. The bound on the total marks is separate. All powers
of T, the rounding of A and d, and the actual copying factor are included.
-/

namespace ExplicitMajority.Pool

open Finset Filter Global Global.Scale Schedule.Exact

variable {l r j : ℕ}

noncomputable def allowance (j l r : ℕ) : ℝ := totalLoss j l * E l r

noncomputable def target (j l r : ℕ) : ℝ :=
  (r:ℝ) * allowance j l r * (D l:ℝ)^(c l + tau)

theorem allowance_nonneg (j l r : ℕ) : 0 ≤ allowance j l r :=
  mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (r_le_E l r))

theorem type_charge (hr : 0 < r) (X : Profile (copies l*r))
    (hx : ((X.shape.lists*X.marks:ℕ):ℝ) ≤ target j l r) :
    (X.charge:ℝ) ≤ X.marks + 2*allowance j l r := by
  have hd : 0 < copies l := dyadic_pos _ _
  have h := allowance_nonneg j l r
  rcases le_total X.shape.lists (copies l*r) with hl|hl
  · have he : X.charge = X.marks := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hr)
      (by rw [X.charge_eq, max_eq_left hl])
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (show 0 < ((copies l*r:ℕ):ℝ) by positivity)
    rw [← Nat.cast_mul, X.charge_eq, max_eq_right hl]
    refine hx.trans ?_
    unfold target
    refine (mul_le_mul_of_nonneg_left (copy_floor l) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    ring

theorem before_copy (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r : ℕ},
    (2:ℝ)^l * ((1+2*(T l:ℝ)^j)*allowance j l r) ≤ ((r*Side.A l:ℕ):ℝ) := by
  filter_upwards [return_reserve j] with l hl
  intro r
  have h : (2:ℝ)*2^l*((1+2*(T l:ℝ)^j)*totalLoss j l) ≤ D l := by exact_mod_cast hl
  have ht := mul_le_mul_of_nonneg_left h ((Nat.cast_nonneg _).trans (r_le_E l r))
  unfold allowance
  linarith only [ht, A_floor l r]

theorem restore (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r : ℕ}, 0 < r →
    ∀ {ι : Type} [Fintype ι] (X : ι → Profile (copies l*r)), Fintype.card ι ≤ T l^j →
    (marks X:ℝ) ≤ allowance j l r →
    (∀ i, (((X i).shape.lists * (X i).marks:ℕ):ℝ) ≤ target j l r) →
    charge (fun i => (X i).expand (2^l*copies l)) ≤ (copies l*r)*Side.A l := by
  filter_upwards [before_copy j] with l hl
  intro r hr ι inst X hc hm hx
  have ha := allowance_nonneg j l r
  have hh : (charge X:ℝ) ≤ (1+2*(T l:ℝ)^j)*allowance j l r := by
    have hq : (Fintype.card ι:ℝ) ≤ (T l:ℝ)^j := by exact_mod_cast hc
    rw [charge, Nat.cast_sum]
    refine (sum_le_sum fun i _ => type_charge hr _ (hx i)).trans ?_
    rw [sum_add_distrib, ← Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul]
    change (marks X:ℝ) + _ ≤ _
    refine (add_le_add hm (mul_le_mul_of_nonneg_right hq (by positivity :
      (0:ℝ) ≤ 2*allowance j l r))).trans_eq ?_
    ring
  have hf : 2^l * charge X ≤ r*Side.A l := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^l)).trans hl
  rw [charge_expand]
  calc
    _ = copies l * (2^l * charge X) := by ring
    _ ≤ copies l * (r*Side.A l) := Nat.mul_le_mul_left _ hf
    _ = _ := (mul_assoc _ _ _).symm

open Round

/-- A sufficient condition for the copied center of one sign. The total
mark premise compares directly with the signed induction's permanent count. -/
theorem returned_center (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r t : ℕ},
    0 < r → ∀ (G : Graphs), Good G → ∀ (P Q : Inputs l r t) (u w f g : Counts l r)
    (y : Fin (size l r t) → Bool),
    P.Valid (T l^j) false y → Q.Valid (T l^j) true y → SideBounds y →
    |signedDiff (high l r t) y| ≤ r →
    ∀ {κ β : ℝ}, 0 ≤ κ → κ ≤ (T l:ℝ)^(j+12) → 0 ≤ β → β ≤ (T l:ℝ)^(j+12) →
    let d := passes (j+13) G P Q u w f g
    d.Arrivals (m l) κ β (E l r) (scale l r) →
    ∀ {ι : Type} [Fintype ι] (X : ι → Profile (copies l*r)), Fintype.card ι ≤ T l^j →
    (marks X:ℝ) ≤ d.permSum (m l) →
    (∀ i, (((X i).shape.lists * (X i).marks:ℕ):ℝ) ≤ target j l r) →
    charge (fun i => (X i).expand (2^l*copies l)) ≤ (copies l*r)*Side.A l := by
  filter_upwards [permanent j, restore j] with l ha hb
  intro r t hr G hg P Q u w f g y hp hq hs hd κ β hk hk' hv hv' d harr ι inst X hc hm hx
  exact hb hr X hc (hm.trans (ha hr G hg P Q u w f g y hp hq hs hd hk hk' hv hv' harr)) hx

end ExplicitMajority.Pool
