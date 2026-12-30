import ExplicitMajority.Central.DealVariance

/-!
# Installing the first edge of the rounded schedule
-/

namespace ExplicitMajority.Central

open Finset Pool Routing Schedule.Exact Global.Scale

variable {l r : ℕ}

def laneBits (l : ℕ) := bits l (baseExp l) - bits l (shrinkExp 2)

def firstRow (l q : ℕ) := if q < mainCut l 1 then q else q-mainCut l 1

def firstEdge (l r : ℕ) (G : Graphs) : Edge (columns l r 1) (columns l r 2) :=
  deal (firstCol l r) (Nat.two_pow_pos (laneBits l))
    (mixerWalk (G r) (laneBits l) (l+root l)) (firstRow l)

def install (G : Graphs) (R : Routes l r) : Routes l r where
  now
    | 0 => R.now 0
    | 1 => firstEdge l r G
    | i+2 => R.now (i+2)
  later := R.later

theorem return_one (l : ℕ) : returnCut l 1 = 2^(l+root l) := by
  rw [returnCut, ite_eq_left (show 1 < m l by have := m_ge l; omega), dyadic, bits_eq,
    width_eval, Schedule.U_one, mul_one, Nat.floor_natCast]

theorem forward_le (l : ℕ) : forward l 1 ≤ 2^(laneBits l + (l+root l)) := by
  exact (cuts l 1).2.trans ((return_one l).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

noncomputable def factor (l : ℕ) := 144*(((l+root l:ℕ):ℝ)+1)^5 + 1

theorem factor_le (hl : 4096 ≤ l) : factor l ≤ (T l:ℝ)^10 := by
  have h := mixer_cost hl 0
  rw [pow_zero, one_mul, zero_add] at h
  have he : ((l+root l:ℕ):ℝ)+1 ≤ 6*(l:ℝ)+1 := by
    exact_mod_cast (by have := (root_le l).trans (Nat.succ_le_succ (Nat.sqrt_le_self l))
                       omega : l+root l+1 ≤ 6*l+1)
  have ht : (1:ℝ) ≤ 6*(l:ℝ)+1 := by simp
  have hh := (pow_le_pow_left₀ (by positivity) he 5).trans
    (pow_le_pow_right₀ ht (by decide : 5 ≤ 7))
  unfold factor
  linarith [one_le_pow₀ ht (n := 7)]

theorem first_variance (G : Graphs) (hr : 0 < r) (hg : Good G)
    {lo hi : ℕ} (hi' : hi ≤ forward l 1)
    (hrw : ∀ q, lo ≤ q → q < hi → firstRow l q = q-lo)
    (A : Fin (columns l r 1) → ℤ) (h : Bool) :
    let y := pile (firstEdge l r G) lo hi A (fun _ => 0) h
    centered y ≤ factor l * ∑ k, (y k:ℝ) :=
  deal_variance (firstCol l r) hr (hg _ hr) hrw
    ((Nat.sub_le _ _).trans (hi'.trans (forward_le l))) A h

theorem empty_pile {n p : ℕ} (π : Edge n p) (u : ℕ) (A F : Fin n → ℤ)
    (h : Bool) (k : Fin p) : pile π u u A F h k = 0 := by
  simp [pile, marks]

end ExplicitMajority.Central
