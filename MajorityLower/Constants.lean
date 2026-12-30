import MajorityLower.Numbers

/-! Rational enclosures used in the calculus comparisons. -/
namespace MajorityLower
noncomputable section

def K : ℝ := 3827391/1000000
def h : ℝ := 7/5
def k : ℝ := 28000/2857
def R : ℝ := 141421356/100000000

theorem h_pos : 0 < h := by norm_num [h]
theorem k_pos : 0 < k := by norm_num [k]
theorem R_pos : 0 < R := by norm_num [R]

set_option exponentiation.threshold 100000

theorem two_lo : 1456847/1000000 ≤ (2:ℝ)^r := by
  convert ratPower 2 1 1456847 1000000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1; norm_num [r,R]

theorem two_hi : (2:ℝ)^r ≤ 145684775/100000000 := by
  convert ratPowerUpper 2 1 145684775 100000000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1; norm_num [r,R]

theorem threeHalf_lo : 124620/100000 ≤ (3/2:ℝ)^r := by
  convert ratPower 3 2 124620 100000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1

theorem half_lo : 68641/100000 ≤ (1/2:ℝ)^r := by
  convert ratPower 1 2 68641 100000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1; norm_num [r,R]

theorem half_hi : (1/2:ℝ)^r ≤ 687/1000 := by
  convert ratPowerUpper 1 2 687 1000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1; norm_num [r,R]

theorem nineFifth_lo : 13758/10000 ≤ (9/5:ℝ)^r := by
  convert ratPower 9 5 13758 10000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1

theorem fifth_lo : 4174/10000 ≤ (1/5:ℝ)^r := by
  convert ratPower 1 5 4174 10000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1; norm_num [r,R]

theorem R_lo : 12069993/10000000 ≤ R^r := by
  convert ratPower 141421356 100000000 12069993 10000000 10857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  all_goals congr 1

theorem rough_young {x : ℝ} (hx : 0 ≤ x) :
    (190231/100000)*x ≤ (1-u) + x^p := by
  rw [← one_mul (x^p)]
  refine youngCert (by norm_num [u]) (by norm_num) (by norm_num) ?_ hx
  convert ratPower 3945160021 2682257100 127853 70500 30857 20000
    (by decide) (by decide) (by decide) (by decide +kernel) using 1
  · norm_num [u,r]
  · congr 1; norm_num [u,p,r]
end
end MajorityLower
