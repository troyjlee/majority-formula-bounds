import ExplicitMajority.Central.Accounting

/-!
# Signed balance through the last pass

The permanent output includes both the ranks beyond each return cut and
the excesses of both caps. At an intermediate pass, one strip is in flight.
-/

namespace ExplicitMajority.Central

open Finset Routing Schedule.Exact Global Global.Scale Round Pool

variable {l r t : ℕ} (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ)

noncomputable def returned (d : Passes) (i : ℕ) :=
  ∑ j ∈ Icc 1 i, (d.sperm j + d.sexcess j)

theorem balance (i : ℕ) :
    let d := trace K R x y
    returned d i + d.signed (i+1) + d.swait i = d.signed 1 := by
  intro d
  induction i with
  | zero =>
    have he : d.W 0 = d.V 0 := by simp [d, trace, layout, forward]
    rw [Passes.swait_eq_zero_of_eq _ he]
    simp [returned]
  | succ i ih =>
    have h : d.signed (i+2) = d.sfwd (i+1) + d.swait i := (received K R x y i).2.2
    have hs := d.signed_split (i+1)
    have hr : returned d (i+1) = returned d i + (d.sperm (i+1) + d.sexcess (i+1)) :=
      sum_Icc_succ_top (by omega) (fun j => d.sperm j + d.sexcess j)
    rw [hr, h]
    linarith

theorem complete :
    let d := trace K R x y
    returned d (m l) = (∑ k, (x k:ℝ)) - ∑ k, (y k:ℝ) := by
  intro d
  have hm : m l - 1 + 1 = m l := by have := m_ge l; omega
  have h : returned d (m l - 1) + d.signed (m l - 1 + 1) + d.swait (m l - 1) = d.signed 1 :=
    balance K R x y (m l - 1)
  have hw : d.W (m l-1) = d.V (m l-1) := by
    change forward l _ = returnCut l _
    rw [forward, ite_eq_right (by omega)]
  have hlast : d.V (m l) = 0 := by simp [d, trace, layout, returnCut]
  have ht : d.sfwd (m l) + d.swait (m l) = 0 := by
    unfold Passes.sfwd Passes.swait
    rw [hlast]
    ring
  have hr : returned d (m l) = returned d (m l-1) + (d.sperm (m l) + d.sexcess (m l)) := by
    conv => lhs; rw [← hm, returned, sum_Icc_succ_top (by omega), hm]
    rfl
  rw [hm, Passes.swait_eq_zero_of_eq _ hw] at h
  have he : d.signed 1 = (∑ k, (x k:ℝ)) - ∑ k, (y k:ℝ) := by
    simp only [d, Passes.signed, trace, layout, run, seed, ↓reduceIte, Bool.false_eq_true,
      Nat.cast_zero, sub_zero, add_zero, sum_sub_distrib]
    erw [sum_first (l := l) x, sum_first (l := l) y, Nat.cast_sum, Nat.cast_sum]
  linarith [d.signed_split (m l)]

/-- The central returns and the omitted side slots together preserve the
input difference exactly, even without a spectral hypothesis. -/
theorem conserved (G : Graphs) {P Q : Inputs l r t} {q : ℕ} {z : Fin (size l r t) → Bool}
    (hp : P.Valid q false z) (hq : Q.Valid q true z) :
    returned (trace K R (P.total G) (Q.total G)) (m l) +
      ((beyond false z (used l t):ℝ) - beyond true z (used l t)) =
      (signedDiff (high l r t) z:ℝ) := by
  rw [complete, ← Nat.cast_sum, ← Nat.cast_sum, P.part_sum G hp, Q.part_sum G hq,
    signedDiff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hh := partition true z (used l t)
  have hl := partition false z (used l t)
  simp only [Bool.false_eq_true, ite_false, ite_true] at hh hl
  rw [← hh, ← hl, Nat.cast_add, Nat.cast_add]
  ring

end ExplicitMajority.Central
