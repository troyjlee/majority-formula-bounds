import ExplicitMajority.Central.Rejoin
import ExplicitMajority.Central.Unpaired

/-!
# Installing both edges into the first rejoining pass
-/

namespace ExplicitMajority.Central

open Pool Routing Global Global.Scale Schedule.Exact Mixer

variable {l r : ℕ}

def front (G : Graphs) (R : Routes l r) : Routes l r where
  now
    | 0 => R.now 0
    | 1 => R.now 1
    | 2 => parallel (2^laneBits l) (rowPerm (G r) (l+root l))
    | i+3 => R.now (i+3)
  later
    | 0 => R.later 0
    | 1 => deal (firstCol l r) (Nat.two_pow_pos (laneBits l))
        (mixerWalk (G r) (laneBits l) (l+root l)) (fun q => q - forward l 1)
    | i+2 => R.later (i+2)

def early (G : Graphs) (R : Routes l r) := install G (front G R)

def strip (K l : ℕ) (x y : Fin r → ℕ) (h : Bool) :=
  lengths (firstCol l r) (forward l 1) (returnCut l 1) ((seed l x y).A (common K l 1)) h

theorem strip_le (K l : ℕ) (x y : Fin r → ℕ) (h : Bool) (j : Fin r) :
    strip K l x y h j ≤ 2^(l+root l) := by
  unfold strip lengths
  exact (Nat.sub_le _ _).trans ((min_le_right _ _).trans_eq (return_one l))

theorem second_cut (l : ℕ) : mainCut l 2 ≤ 2^(l+root l) := by
  refine ((cuts l 2).1.trans (cuts l 2).2).trans ?_
  rw [← return_one, returnCut, returnCut, ite_eq_left (show 2 < m l by have := m_ge l; omega),
    ite_eq_left (show 1 < m l by have := m_ge l; omega)]
  apply dyadic_mono
  rw [width_eval, width_eval, Schedule.U_two, Schedule.U_one]
  linarith [v_bounds.2]

theorem third_main (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ) (h : Bool) :
    let S := run K (early G R) x y 2
    (run K (early G R) x y 3).main h =
      rejoin (G r) (laneBits l) (l+root l) (mainCut l 2)
        (S.A (common K l 2)) (S.F (companion K l 2)) (strip K l x y h) h := by
  intro S
  funext k
  obtain ⟨⟨j,e⟩,rfl⟩ := (finProdFinEquiv (m := r) (n := 2^laneBits l)).surjective k
  rw [run]
  simp only [advance, rejoin, delayed, Equiv.symm_apply_apply]
  refine congrArg₂ (· + ·) rfl ?_
  exact pile_cyclic (s := l+root l) (lo := forward l 1) (hi := returnCut l 1)
    (row := fun q => q-forward l 1) (firstCol l r) (G r)
    (fun _ _ _ => rfl) ((seed l x y).A (common K l 1)) h j e

end ExplicitMajority.Central
