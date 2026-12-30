import ExplicitMajority.Central.FourthFit
import ExplicitMajority.Central.Pack

/-!
# The permanent output bound with the full initial segment instantiated

The first pending receiver is pass five. It contracts the ordered
coordinate before mixing the incoming intervals.
-/

namespace ExplicitMajority.Central

open Filter Global Global.Scale Pool Round

variable {l r t : ℕ} {α : Type}

def buildFour (j : ℕ) (G : Graphs) (R : Routes l r) (W V : Columns l r t α) (c : α → ℕ) :=
  builder j G (fourth G R) W V c

theorem before_contraction (j q : ℕ) (hq : 1 ≤ q) : ∀ᶠ l : ℕ in atTop,
    ∀ {α : Type} {r t : ℕ}, 0 < r → ∀ (G : Graphs), Good G →
    ∀ (R : Routes l r) (W V : Columns l r t α)
    (c : α → ℕ) (x : α → Bool) (z : Fin (size l r t) → Bool),
    W.Sorted (flag false x) → V.Sorted (flag true x) →
    let P := W.inputs (flag false x)
    let Q := V.inputs (flag true x)
    P.Valid (T l^j) false z → Q.Valid (T l^j) true z → SideBounds z →
    |signedDiff (high l r t) z| ≤ r →
    Description q (j+13) G (throughFour G R) (P.total G) (Q.total G) 5 →
    let out := buildFour j G R W V c
    let a := count x false (out false)
    let b := count x true (out true)
    (a:ℝ) + b ≤ allowance j l r ∧
    (a:ℤ) - b + ((beyond false z (used l t):ℤ) - beyond true z (used l t)) =
      signedDiff (high l r t) z := by
  filter_upwards [verified j q hq, extend_four (j+13) q hq] with l hv he
  intro α r t hr G hg R W V c x z hw hw' P Q hp hp' hs hd h
  exact hv hr G hg (fourth G R) W V c x z hw hw' hp hp' hs hd (he G R _ _ h)

theorem initial_bound (j q : ℕ) (hq : 1 ≤ q) : ∀ᶠ l : ℕ in atTop,
    ∀ {r : ℕ}, 0 < r → ∀ (G : Graphs), Good G → ∀ (R : Routes l r)
    (c : Fin (size l r 0) → ℕ) (y : Fin (size l r 0) → Bool), Init.Budget l r y →
    |signedDiff (high l r 0) y| ≤ r →
    let W := start l r false
    let V := start l r true
    Description q (j+13) G (throughFour G R) ((W.inputs (flag false y)).total G)
      ((V.inputs (flag true y)).total G) 5 →
    let out := buildFour j G R W V c
    (count y false (out false):ℝ) + count y true (out true) ≤ allowance j l r := by
  filter_upwards [before_contraction j q hq] with l h
  intro r hr G hg R c y hy hd W V hm
  have hs : SideBounds y := fun _ i hi => by simp [levels] at hi
  exact (h hr G hg R W V c y y (start_sorted false hy) (start_sorted true hy)
    (start_valid false hy) (start_valid true hy) hs hd hm).1

end ExplicitMajority.Central
