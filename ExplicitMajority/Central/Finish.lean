import ExplicitMajority.Central.Tails
import ExplicitMajority.Central.Balance

/-!
# All permanent output formulas before copying
-/

namespace ExplicitMajority.Central

open Finset Pool Round Schedule.Exact Global Global.Scale Routing

variable {α : Type} {l r t : ℕ} (c : α → ℕ) (K : ℕ) (R : Routes l r)
  (B : Lists α (columns l r 1))

def atPass (i : ℕ) :=
  output c (network c K R B i) (common K l i) (companion K l i) (returnCut l i)

def finish (h : Bool) :=
  (listOn (Icc 1 (m l)) fun i => atPass c K R B i h).flatten

theorem count_finish (h : Bool) (x : α → Bool) :
    (count x h (finish c K R B h):ℝ) =
      ∑ i ∈ Icc 1 (m l), (count x h (atPass c K R B i h):ℝ) := by
  have he (a : List (List (Formula α))) : count x h a.flatten = value (count x h) a := by
    induction a with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatten_cons, count_append, ih]
      simp [value]
  rw [finish, he, value_listOn, Nat.cast_sum]

theorem atPass_count (x : α → Bool) {u w : Fin r → ℕ} (hb : read x B = seed l u w) (i : ℕ) :
    let d := trace K R u w
    let a : ℝ := count x false (atPass c K R B i false)
    let b : ℝ := count x true (atPass c K R B i true)
    a + b = d.perm i + d.excess i ∧ a - b = d.sperm i + d.sexcess i := by
  have hl : 1 ≤ common K l i := Nat.mul_pos (dyadic_pos _ _) (boost_pos _ _)
  have hk : 1 ≤ companion K l i := Nat.mul_pos (dyadic_pos _ _) (boost_pos _ _)
  have h := output_count c (network c K R B i) _ _ (returnCut l i) x hl hk
  simp only [network_read c K R B x hb] at h
  exact h

theorem finish_count (x : α → Bool) {u w : Fin r → ℕ} (hb : read x B = seed l u w) :
    let d := trace K R u w
    let a : ℝ := count x false (finish c K R B false)
    let b : ℝ := count x true (finish c K R B true)
    a + b = d.permSum (m l) ∧ a - b = returned d (m l) := by
  dsimp only
  rw [count_finish, count_finish, ← sum_add_distrib, ← sum_sub_distrib]
  exact ⟨sum_congr rfl fun i _ => (atPass_count c K R B x hb i).1,
    sum_congr rfl fun i _ => (atPass_count c K R B x hb i).2⟩

/-- End-to-end signed conservation with the actual formulas and unprocessed
side slots, before copying. The destination map is arbitrary. -/
theorem finish_signed (G : Graphs) (W V : Columns l r t α) (x : α → Bool)
    (hw : W.Sorted (flag false x)) (hv : V.Sorted (flag true x))
    {q : ℕ} {z : Fin (size l r t) → Bool}
    (hp : (W.inputs (flag false x)).Valid q false z)
    (hq : (V.inputs (flag true x)).Valid q true z) :
    let a := count x false (finish c K R (first G W V) false)
    let b := count x true (finish c K R (first G W V) true)
    (a:ℤ) - b + ((beyond false z (used l t):ℤ) - beyond true z (used l t)) =
      signedDiff (high l r t) z := by
  have h := conserved K R G hp hq
  rw [← (finish_count c K R _ x (first_read G W V x hw hv)).2] at h
  dsimp only
  exact_mod_cast h

end ExplicitMajority.Central
