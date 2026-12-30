import ExplicitMajority.Pool.Pooled

/-!
# The actual first comparison for the signed induction

The remaining count tables are arbitrary. Overwrite their first entries with
the pooled counts on the two signs and zero companion counts.
-/

namespace ExplicitMajority.Pool

open Finset Global Global.Scale Round Routing Schedule.Exact

variable {l r t j : ℕ}

def firstCol (l r : ℕ) : Fin (columns l r 1) ≃ Fin r :=
  finCongr (by simp [columns, lanes])

def feed (x : Fin r → ℕ) (u : Counts l r) : Counts l r :=
  fun i => if hi : i = 1 then fun k =>
    x (finCongr (by simp [hi, columns, lanes] : columns l r i = r) k) else u i

theorem feed_one (x : Fin r → ℕ) (u : Counts l r) :
    feed x u 1 = fun k => x (firstCol l r k) := by
  simp [feed, firstCol]

theorem feed_later (x : Fin r → ℕ) (u : Counts l r) {i : ℕ} (hi : 2 ≤ i) :
    feed x u i = u i := dite_eq_right (by omega)

theorem sum_first (x : Fin r → ℕ) :
    ∑ k, (x (firstCol l r k):ℝ) = (∑ k, x k : ℕ) := by
  rw [Equiv.sum_comp (firstCol l r) (fun k => (x k:ℝ)), Nat.cast_sum]

theorem var_first (x : Fin r → ℕ) :
    sqDev (fun k => x (firstCol l r k)) (meanQ (fun k => x (firstCol l r k))) =
      variation x (∑ k, x k) := by
  have he : Fintype.card (Fin (columns l r 1)) = r := by simp [columns, lanes]
  rw [sqDev, meanQ_cast, he, sum_first]
  exact (firstCol l r).sum_comp (fun k => ((x k:ℝ) - (∑ i, x i : ℕ)/r)^2)

noncomputable def scale (l r i : ℕ) := E l r * (D l:ℝ)^Schedule.U l i

theorem J_le_scale (l r : ℕ) : ((r*Side.A l:ℕ):ℝ) ≤ scale l r 1 := by
  rw [scale, Schedule.U_one, Real.rpow_one]
  exact J_le l r

def passes (K : ℕ) (G : Graphs) (P Q : Inputs l r t) (u w f g : Counts l r) :=
  layout K l r (feed (P.total G) u) (feed (Q.total G) w)
    (feed (fun _ => 0) f) (feed (fun _ => 0) g)

theorem firstPass (K : ℕ) (G : Graphs) (P Q : Inputs l r t) (u w f g : Counts l r)
    (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G) {y : Fin (size l r t) → Bool}
    (hp : P.Valid (T l^j) false y) (hq : Q.Valid (T l^j) true y)
    (hs : SideBounds y) (hd : |signedDiff (high l r t) y| ≤ r) :
    (passes K G P Q u w f g).FirstPass (scale l r) (E l r) 4 (2*(T l:ℝ)^(j+12)) 2 := by
  have hu : (↑(∑ k, P.total G k : ℕ):ℝ) ≤ 2*((r*Side.A l:ℕ):ℝ) := by
    exact_mod_cast P.total_le G hl hp hs
  have hw : (↑(∑ k, Q.total G k : ℕ):ℝ) ≤ 2*((r*Side.A l:ℕ):ℝ) := by
    exact_mod_cast Q.total_le G hl hq hs
  constructor
  · simp only [Passes.mass, passes, layout, feed_one, sum_add_distrib]
    erw [sum_first (l := l) (P.total G), sum_first (l := l) (Q.total G)]
    linarith [J_le_scale l r]
  · simp [Passes.cmass, passes, layout, feed_one]
  · simp only [Passes.var, passes, layout, feed_one]
    erw [var_first (l := l) (P.total G), var_first (l := l) (Q.total G)]
    refine (add_le_add (P.pooled G hl hr hg hp hs) (Q.pooled G hl hr hg hq hs)).trans ?_
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (J_le_scale l r) (by positivity)
  · simp only [Passes.signed, passes, layout, feed_one, Nat.cast_zero, sub_zero, add_zero,
      sum_sub_distrib]
    erw [sum_first (l := l) (P.total G), sum_first (l := l) (Q.total G), P.part_sum G hp, Q.part_sum G hq]
    exact drift hl y hs hd

end ExplicitMajority.Pool
