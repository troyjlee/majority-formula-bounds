import ExplicitMajority.Pool.Ratios
import ExplicitMajority.Pool.Pooled
import ExplicitMajority.Routing.Transfer

/-!
# From mixed counts to integer transfer budgets

Charge a tail at cutoff z using the integer inequality overflow * z ≤ p * mass.
The transfer ratio pays for all copies and the change of budget at the target.
-/

namespace ExplicitMajority.Pool

open Global.Scale Side Finset Routing

variable {l r n j i k : ℕ}

def overflow (y : Fin n → ℕ) (z : ℕ) := ∑ t, (y t - z)

theorem overflow_le {p mass J z : ℕ} {y : Fin n → ℕ} (hn : 0 < n) (hz : 0 < z)
    (hm : 2*mass ≤ n*z) (hv : variation y mass ≤ (p:ℝ)*J) :
    overflow y z * z ≤ p*J := by
  have hm' : 2*((mass:ℝ)/n) ≤ z := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (z:ℝ)]
    exact_mod_cast hm
  have hh := (tails hv (by positivity : 0 < (z:ℝ)) hm').1
  have he (t : Fin n) : max ((y t:ℝ) - z) 0 = ((y t - z : ℕ):ℝ) := by
    rcases le_total (y t) z with ht|ht
    · rw [Nat.sub_eq_zero_of_le ht, Nat.cast_zero, max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast ht)
    · rw [Nat.cast_sub ht, max_eq_left]
      exact sub_nonneg.mpr (by exact_mod_cast ht)
  simp only [he, ← Nat.cast_sum, le_div_iff₀ (by positivity : (0:ℝ) < 2*z)] at hh
  have ht : overflow y z * (2*z) ≤ p*J := by unfold overflow; exact_mod_cast hh
  exact (Nat.mul_le_mul_left _ (by omega)).trans ht

/-- Copied marks consume at most one T^a-th of the destination's budget. -/
def paid (l r a dest x : ℕ) :=
  T l^a * (2^l * Schedule.Exact.copies l) * x * (U l * H l^dest) ≤
    (Schedule.Exact.copies l*r)*A l

theorem pay {p a dest m x z source : ℕ} (hz : 0 < z)
    (hm : m*source ≤ r*A l) (hx : x*z ≤ p*m)
    (hr : T l^a*p*2^l*(U l*H l^dest) ≤ source*z) :
    paid l r a dest x := by
  let d := Schedule.Exact.copies l
  unfold paid
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = d*(T l^a*2^l*(U l*H l^dest))*(x*z) := by unfold d; ring
    _ ≤ d*(T l^a*2^l*(U l*H l^dest))*(p*m) := Nat.mul_le_mul_left _ hx
    _ = d*m*(T l^a*p*2^l*(U l*H l^dest)) := by ring
    _ ≤ d*m*(source*z) := Nat.mul_le_mul_left _ hr
    _ = d*(m*source)*z := by ring
    _ ≤ d*(r*A l)*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = _ := by unfold d; ring

theorem paid_mono {a dest x y : ℕ} (hp : paid l r a dest x) (hy : y ≤ x) :
    paid l r a dest y :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)) hp

theorem paid_inward {a x : ℕ} (hl : 4096 ≤ l) (ht : T l^a ≤ H l) (hi : depth l ≤ i)
    (hx : x*(U l*H l^i) ≤ r*A l) : paid l r a (i-depth l) x := by
  apply pay (z := 1) (p := 1) one_pos hx (by simp)
  rw [mul_one, mul_one]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans (inward hl hi)

theorem paid_successive {a p m : ℕ} {y : Fin (r*S l i) → ℕ}
    (hl : 4096^2 ≤ l) (hr : 0 < r) (ht : T l^a*p ≤ H l)
    (hi : i ≤ k+depth l) (hm : m*(U l*H l^i) ≤ r*A l)
    (hv : variation y m ≤ (p:ℝ)*m) :
    paid l r a (k+1) (overflow y (cut l i k)) := by
  have hn : 0 < r*S l i := Nat.mul_pos hr (Nat.two_pow_pos _)
  apply pay (p := p) (cut_pos l i k) hm
    (overflow_le hn (cut_pos l i k) (cut_mean hl hi hm) hv)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans (successive (by omega) hi)

theorem paid_outward {a p m : ℕ} {y : Fin (r*S l i) → ℕ}
    (hl : 4096^2 ≤ l) (hr : 0 < r) (ht : T l^a*p ≤ H l)
    (hm : m*(U l*H l^i) ≤ r*A l) (hv : variation y m ≤ (p:ℝ)*m) :
    paid l r a (i+block l) (overflow y (K l)) := by
  have hn : 0 < r*S l i := Nat.mul_pos hr (Nat.two_pow_pos _)
  have hh := cut_mean hl (show i ≤ i+depth l by omega) hm
  rw [cut_last] at hh
  have hk : 0 < K l := Nat.two_pow_pos _
  apply pay (p := p) hk hm (overflow_le hn hk hh hv)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans (outward hl i)

theorem paid_exterior {a p m : ℕ} {y : Fin r → ℕ}
    (hl : 4096^2 ≤ l) (hr : 0 < r) (ht : T l^a*p ≤ H l)
    (hm : m ≤ r*A l) (hv : variation y m ≤ (p:ℝ)*(r*A l:ℕ)) :
    paid l r a (first l) (overflow y (K l)) := by
  have hh : 2*m ≤ r*K l := by
    refine (Nat.mul_le_mul_left 2 hm).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (central_mean hl)
  have hk : 0 < K l := Nat.two_pow_pos _
  apply pay (p := p) hk (show r*A l*1 ≤ r*A l by simp) (overflow_le hr hk hh hv)
  rw [one_mul]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans (exterior hl)

end ExplicitMajority.Pool
