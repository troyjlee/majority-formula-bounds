import ExplicitMajority.Pool.Start

/-!
# The first signed comparison, including the initial round

For every possible continuation, the entries of the computed first block
coincide with the ranks of the signed integer A in the routing induction.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Round Routing Schedule.Exact

variable {l r t j : ℕ} {α : Type}

def opening (K : ℕ) (G : Graphs) (W V : Columns l r t α) (c : α → ℕ)
    (k : Fin (columns l r 1)) :=
  gate G W V c (common K l 1) (firstCol l r k)

theorem opening_spec (K : ℕ) (G : Graphs) (W V : Columns l r t α)
    (u w f g : Counts l r) (c : α → ℕ) (x : α → Bool)
    (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G)
    (hw : W.Sorted (flag false x)) (hv : V.Sorted (flag true x))
    {y : Fin (size l r t) → Bool}
    (hp : (W.inputs (flag false x)).Valid (T l^j) false y)
    (hq : (V.inputs (flag true x)).Valid (T l^j) true y)
    (hs : SideBounds y) (hd : |signedDiff (high l r t) y| ≤ r) :
    let d := passes K G (W.inputs (flag false x)) (V.inputs (flag true x)) u w f g
    d.FirstPass (scale l r) (E l r) 4 (2*(T l:ℝ)^(j+12)) 2 ∧
      ∀ k i, (opening K G W V c k i).eval x =
        decide ((i.val:ℤ)+1-common K l 1 ≤ d.A 1 k) := by
  intro d
  refine ⟨firstPass K G _ _ u w f g hl hr hg hp hq hs hd, ?_⟩
  intro k i
  rw [opening, gate_eval _ _ _ _ _ _ _ hr x hw hv hp hq]
  simp only [d, Passes.A, passes, layout, feed_one]

theorem start_spec (j K : ℕ) (G : Graphs) (u w f g : Counts l r)
    (c : Fin (size l r 0) → ℕ) (y : Fin (size l r 0) → Bool)
    (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G) (hy : Init.Budget l r y)
    (hd : |signedDiff (high l r 0) y| ≤ r) :
    let W := start l r false
    let V := start l r true
    let d := passes K G (W.inputs (flag false y)) (V.inputs (flag true y)) u w f g
    d.FirstPass (scale l r) (E l r) 4 (2*(T l:ℝ)^(j+12)) 2 ∧
      ∀ k i, (opening K G W V c k i).eval y =
        decide ((i.val:ℤ)+1-common K l 1 ≤ d.A 1 k) :=
  opening_spec K G _ _ u w f g c y hl hr hg (start_sorted false hy) (start_sorted true hy)
    (start_valid false hy) (start_valid true hy)
    (fun _ i hi => by simp [levels] at hi) hd

theorem start_price : ∃ C : ℝ, 0 < C ∧
    ∀ (l r K : ℕ) (G : Graphs) (c : Fin (size l r 0) → ℕ),
    (∑ k, ∑ i, (((opening K G (start l r false) (start l r true) c k i).charge c:ℕ):ℝ)) ≤
      C * (common K l 1:ℝ)^γ * Real.log (2*(maxHeight l 0:ℝ))^2 * ∑ i, (c i:ℝ) := by
  obtain ⟨C,hC,h⟩ := gate_charge
  refine ⟨C,hC,fun l r K G c => ?_⟩
  have h' := h G (start l r false) (start l r true) c (common K l 1)
  rw [start_cost, Nat.cast_sum] at h'
  refine le_trans (le_of_eq ?_) h'
  exact (firstCol l r).sum_comp (fun k =>
    ∑ i, (((gate G (start l r false) (start l r true) c (common K l 1) k i).charge c:ℕ):ℝ))

end ExplicitMajority.Pool
