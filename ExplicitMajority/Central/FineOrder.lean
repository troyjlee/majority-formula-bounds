import ExplicitMajority.Central.DealVariance
import ExplicitMajority.Central.LaneVariance

/-!
# Order and distance of the lanes produced by a cyclic deal
-/

namespace ExplicitMajority.Central

open Finset Pool Global.Reader Mixer Routing

variable {r η s : ℕ}

def residue {H : ℕ} (h : Bool) (e : Fin H) := if h then e.rev else e

def piece {H : ℕ} (a : Fin r → ℕ) (e : Fin H) (j : Fin r) := laneLen H e.val 0 (a j)

theorem piece_eq {H : ℕ} (a : Fin r → ℕ) (e : Fin H) (j : Fin r) :
    piece a e j = cdiv (a j-e.val) H := by
  have hH := Nat.zero_lt_of_lt e.isLt
  have h0 : cdiv 0 H = 0 := Nat.eq_zero_of_le_zero ((cdiv_le_iff hH).mpr (by simp))
  simp [piece, laneLen, h0]

theorem piece_bound {H : ℕ} (a : Fin r → ℕ) (e : Fin H) (j : Fin r) : piece a e j ≤ a j := by
  have hH := Nat.zero_lt_of_lt e.isLt
  rw [piece_eq, cdiv_le_iff hH]
  exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hH)

def cyclic (σ : Graph r) (s : ℕ) (a : Fin r → ℕ) (e : Fin (2^η)) :=
  mixCount (rowPerm σ s) (fun _ => 0) (piece a e)

theorem cyclic_eq (σ : Graph r) (a : Fin r → ℕ) (k : Fin r) (e : Fin (2^η)) :
    fine (mixerWalk σ η s) (2^η) a (finProdFinEquiv (k,e)) = cyclic σ s a e k := by
  have h : laneLo (2^η) e.val 0 = 0 := by
    rw [laneLo, Nat.zero_sub]
    exact Nat.eq_zero_of_le_zero ((cdiv_le_iff (Nat.two_pow_pos η)).mpr (by simp))
  simp only [fine, Equiv.symm_apply_apply, mixerWalk_eq, laneCount_eq _ _ e.isLt]
  rw [show rowPerm (w := r) (fun _ => Equiv.refl _) η e.val = Equiv.refl _ from idle_walk _ _ _ _]
  rw [h]
  rfl

theorem cyclic_anti (σ : Graph r) (a : Fin r → ℕ) {e f : Fin (2^η)} (hef : e ≤ f)
    (k : Fin r) : cyclic σ s a f k ≤ cyclic σ s a e k := by
  unfold cyclic mixCount
  apply sum_le_sum
  intro j _
  apply card_le_card
  apply filter_subset_filter
  intro i hi
  rw [mem_Ico, piece_eq] at hi ⊢
  have hm := cdiv_mono (Nat.two_pow_pos η) (Nat.sub_le_sub_left (show e.val ≤ f.val from hef) (a j))
  omega

theorem cyclic_sum (σ : Graph r) (s : ℕ) (a : Fin r → ℕ) (e : Fin (2^η)) :
    ∑ k, cyclic σ s a e k = laneMass (2^η) a e := by
  rw [cyclic, sum_mixCount]
  rfl

theorem cyclic_distance (σ : Graph r) (s : ℕ) (a : Fin r → ℕ) (e f : Fin (2^η)) :
    ∑ k, |(cyclic σ s a e k:ℤ) - cyclic σ s a f k| ≤ r := by
  wlog h : e ≤ f generalizing e f
  · simp_rw [abs_sub_comm (a := (cyclic σ s a e _:ℤ))]
    exact this f e (le_of_not_ge h)
  simp only [fun k => abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr
    (cyclic_anti (s := s) σ a h k))), sum_sub_distrib, ← Nat.cast_sum, cyclic_sum]
  have h1 := lane_bounds a e
  have h2 := lane_bounds a f
  omega

end ExplicitMajority.Central
