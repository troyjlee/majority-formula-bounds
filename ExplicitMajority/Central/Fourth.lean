import ExplicitMajority.Central.Separation
import ExplicitMajority.Central.PrefixFit

/-!
# The final receiver before the first contraction

Pass four receives the two main strips from passes three and two.
Only the split of pass three supplies its companion.
-/

namespace ExplicitMajority.Central

open Filter Pool Routing Mixer Global Global.Scale Schedule.Exact

variable {l r : ℕ}

def rowThree (l q : ℕ) := if q < mainCut l 3 then q else q - mainCut l 3

def fourth (G : Graphs) (R : Routes l r) : Routes l r where
  now
    | 0 => R.now 0
    | 1 => R.now 1
    | 2 => R.now 2
    | 3 => parallel (lanes l 3) (rowPerm (G r) (l+root l) ∘ rowThree l)
    | i+4 => R.now (i+4)
  later
    | 0 => R.later 0
    | 1 => R.later 1
    | 2 => parallel (lanes l 2) (rowPerm (G r) (l+root l) ∘ (fun q => q - forward l 2))
    | i+3 => R.later (i+3)

def throughFour (G : Graphs) (R : Routes l r) := early G (fourth G R)

theorem return_le {i : ℕ} (hi : Schedule.U l i ≤ 1) : returnCut l i ≤ 2^(l+root l) := by
  rw [← return_one, returnCut, returnCut, ite_eq_left (show 1 < m l by have := m_ge l; omega)]
  split
  · apply dyadic_mono
    rwa [width_eval, width_eval, Schedule.U_one]
  · exact Nat.zero_le _

theorem three_width (l : ℕ) : forward l 3 ≤ 2^(l+root l) := by
  refine (cuts l 3).2.trans (return_le ?_)
  have hs := Schedule.U_step l 2 le_rfl
  rw [Schedule.U_two, Schedule.delta_even 2 (by decide)] at hs
  linarith [v_bounds.2, c_pos l]

variable (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ)

def outgoing (lo hi : ℕ) (h : Bool) :=
  let S := run K (throughFour G R) x y 3
  pile ((throughFour G R).now 3) lo hi (S.A (common K l 3)) (S.F (companion K l 3)) h

def waiting (h : Bool) :=
  let S := run K (throughFour G R) x y 2
  pile ((throughFour G R).later 2) (forward l 2) (returnCut l 2)
    (S.A (common K l 2)) (S.F (companion K l 2)) h

theorem fourth_main (h : Bool) :
    (run K (throughFour G R) x y 4).main h = fun k =>
      outgoing K G R x y 0 (mainCut l 3) h k + waiting K G R x y h k := by
  rw [run]
  rfl

theorem fourth_aux (h : Bool) :
    (run K (throughFour G R) x y 4).aux h = outgoing K G R x y (mainCut l 3) (forward l 3) h := by
  rw [run]
  rfl

theorem outgoing_prefixes {lo hi : ℕ} (hu : hi ≤ forward l 3)
    (hr : ∀ q, lo ≤ q → q < hi → rowThree l q = q-lo) (h : Bool) :
    Prefixes (G r) (lanes l 4) (l+root l) (outgoing K G R x y lo hi h) (34*r) := by
  have hn : ¬ Schedule.splitPass l 2 := fun h => by have := h.1; omega
  have hf (j) := no_companion K (throughFour G R) x y (by decide : 1 ≤ 2)
    (by have := m_ge l; omega) hn j
  exact prefixes (F := (run K (throughFour G R) x y 3).F (companion K l 3)) hr
    (hu.trans (three_width l)) (third_close K G (fourth G R) x y)
    (fun j => (congrArg Int.natAbs (hf j)).le.trans (Nat.zero_le _)) h

theorem waiting_prefixes (K : ℕ) : ∀ᶠ l : ℕ in Filter.atTop, ∀ {r : ℕ} (G : Graphs)
    (R : Routes l r) (x y : Fin r → ℕ) (h : Bool),
    Prefixes (G r) (lanes l 4) (l+root l) (waiting K G R x y h) (2*r) := by
  filter_upwards [waiting_main_only K] with l hb
  intro r G R x y h
  have hf := hb (throughFour G R) x y 1 le_rfl (by have := m_ge l; omega)
  have hu : returnCut l 2 ≤ 2^(l+root l) :=
    return_le (by rw [Schedule.U_two]; linarith [v_bounds.2])
  exact prefixes (ρ := fun q => q - forward l 2) (fun _ _ _ => rfl) hu
    (second_close K G (front G (fourth G R)) x y).1 hf h

end ExplicitMajority.Central
