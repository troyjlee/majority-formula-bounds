import ExplicitMajority.Central.ThirdCharge
import ExplicitMajority.Central.Certificate
import ExplicitMajority.Central.Bounds

/-!
# The central output under band descriptions from pass four onward

The first three passes require no lane hypotheses. The signed identity
holds for every choice of the remaining routes, without the descriptions.
-/

namespace ExplicitMajority.Central

open Finset Filter Pool Global Global.Scale Round Schedule.Exact

variable {l r t q : ℕ} {α : Type}

theorem extend (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ)
    (hl : 4096 ≤ l) (hq : 1 ≤ q) (h : Description q K G (early G R) x y 4) :
    Description q K G (early G R) x y := by
  constructor
  · intro i hi hm b
    rcases hi.eq_or_lt with he|he
    · subst i
      exact third_fits K G R x y b hl hq
    · exact h.main i he hm b
  · intro i hi hm he b
    exact h.aux i (by omega) hm he b

def builder (j : ℕ) (G : Graphs) (R : Routes l r) (W V : Columns l r t α) (c : α → ℕ) :=
  finish c (j+13) (early G R) (first G W V)

theorem verified (j q : ℕ) (hq : 1 ≤ q) : ∀ᶠ l : ℕ in atTop, ∀ {α : Type} {r t : ℕ},
    0 < r → ∀ (G : Graphs), Good G → ∀ (R : Routes l r) (W V : Columns l r t α)
    (c : α → ℕ) (x : α → Bool) (z : Fin (size l r t) → Bool),
    W.Sorted (flag false x) → V.Sorted (flag true x) →
    let P := W.inputs (flag false x)
    let Q := V.inputs (flag true x)
    P.Valid (T l^j) false z → Q.Valid (T l^j) true z → SideBounds z →
    |signedDiff (high l r t) z| ≤ r →
    Description q (j+13) G (early G R) (P.total G) (Q.total G) 4 →
    let out := builder j G R W V c
    let a := count x false (out false)
    let b := count x true (out true)
    (a:ℝ) + b ≤ allowance j l r ∧
    (a:ℤ) - b + ((beyond false z (used l t):ℤ) - beyond true z (used l t)) =
      signedDiff (high l r t) z := by
  filter_upwards [eventually_ge_atTop 4096, later_of_description q, finish_bound j]
    with l hl ha hb
  intro α r t hr G hg R W V c x z hw hv P Q hp hp' hs hd h
  have hm := ha hr G hg (j+13) j _ _ _ (extend _ G R _ _ hl hq h)
  exact ⟨hb hr G hg (front G R) W V c x z hw hv hp hp' hs hd hm,
    finish_signed c (j+13) (early G R) G W V x hw hv hp hp'⟩

theorem initial_signed (j : ℕ) (G : Graphs) (R : Routes l r)
    (c : Fin (size l r 0) → ℕ) {y : Fin (size l r 0) → Bool} (hy : Init.Budget l r y) :
    let out := builder j G R (start l r false) (start l r true) c
    (count y false (out false):ℤ) - count y true (out true) = signedDiff (high l r 0) y := by
  have h := finish_signed c (j+13) (early G R) G (start l r false) (start l r true) y
    (start_sorted false hy) (start_sorted true hy) (start_valid (j := j) false hy)
    (start_valid true hy)
  have he : used l 0 = levels l 0 := by simp [used, levels]
  simp only [he, beyond_last, sub_self, add_zero] at h
  exact h

end ExplicitMajority.Central
