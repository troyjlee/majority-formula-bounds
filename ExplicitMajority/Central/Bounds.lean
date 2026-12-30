import ExplicitMajority.Central.Finish
import ExplicitMajority.Central.Arrivals
import ExplicitMajority.Pool.Return

/-!
# The signed induction for evaluated output formulas
-/

namespace ExplicitMajority.Central

open Filter Global Global.Scale Pool Round Routing

theorem permanent (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r t : ℕ}, 0 < r →
    ∀ (G : Graphs), Good G → ∀ (R : Routes l r) (P Q : Inputs l r t) (y : Fin (size l r t) → Bool),
    P.Valid (T l^j) false y → Q.Valid (T l^j) true y → SideBounds y →
    |signedDiff (high l r t) y| ≤ r →
    let d := trace (j+13) (install G R) (P.total G) (Q.total G)
    Later d l r j → d.permSum (m l) ≤ allowance j l r := by
  filter_upwards [Pool.permanent j, eventually_ge_atTop 4096] with l h hl
  intro r t hr G hg R P Q y hp hq hs hd d hmix
  have ha := arrivals j (j+13) G R (P.total G) (Q.total G) hl hr hg hmix
  unfold d
  rw [trace_eq] at ha ⊢
  exact h hr G hg P Q _ _ _ _ y hp hq hs hd (by positivity) le_rfl (by positivity) le_rfl ha

theorem finish_bound (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {α : Type} {r t : ℕ}, 0 < r →
    ∀ (G : Graphs), Good G → ∀ (R : Routes l r) (W V : Columns l r t α)
    (c : α → ℕ) (x : α → Bool) (y : Fin (size l r t) → Bool),
    W.Sorted (flag false x) → V.Sorted (flag true x) →
    let P := W.inputs (flag false x)
    let Q := V.inputs (flag true x)
    P.Valid (T l^j) false y → Q.Valid (T l^j) true y → SideBounds y →
    |signedDiff (high l r t) y| ≤ r →
    Later (trace (j+13) (install G R) (P.total G) (Q.total G)) l r j →
    let out := finish c (j+13) (install G R) (first G W V)
    ((count x false (out false):ℝ) + count x true (out true)) ≤ allowance j l r := by
  filter_upwards [permanent j] with l h
  intro α r t hr G hg R W V c x y hw hv P Q hp hq hs hd hmix
  exact (finish_count c (j+13) (install G R) _ x (first_read G W V x hw hv)).1.le.trans
    (h hr G hg R P Q y hp hq hs hd hmix)

end ExplicitMajority.Central
