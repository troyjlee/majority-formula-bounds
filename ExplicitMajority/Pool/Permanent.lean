import ExplicitMajority.Pool.FirstPass

/-!
# Permanent marks for the rounded schedule

Only the later arrival identities and mixer estimates enter as routing
hypotheses. The pooled comparison supplies the first pass and the computed
layout supplies every scale relation, including the terminal cut.
-/

namespace ExplicitMajority.Pool

open Global Global.Scale Round Routing Schedule.Exact Filter

variable {l j : ℕ} {κ β : ℝ}

theorem loss_bound (hl : 4096 ≤ l) (hk : κ ≤ (T l:ℝ)^(j+12))
    (hb : β ≤ (T l:ℝ)^(j+12)) :
    Routing.loss κ 4 β 4 (2*(T l:ℝ)^(j+12)) 2 ≤ Schedule.loss (j+13) l := by
  have ht : (4096:ℝ) ≤ T l := by
    exact_mod_cast hl.trans (Nat.le_trans (Nat.le_add_right _ _) (base_le l))
  have ht' : (1:ℝ) ≤ T l := by linarith
  have hp : (1:ℝ) ≤ (T l:ℝ)^(j+12) := one_le_pow₀ ht'
  have hm : 1 ≤ m l := by have := m_ge l; omega
  calc
    _ ≤ (T l:ℝ)^(j+12) * 4096 := by unfold Routing.loss lossK; linarith
    _ ≤ (T l:ℝ)^(j+12) * T l := by gcongr
    _ = (T l:ℝ)^(j+13) := (pow_succ _ (j+12)).symm
    _ ≤ _ := pow_le_pow_right₀ ht' (Nat.le_mul_of_pos_right _ hm)

def totalLoss (j l : ℕ) := T l ^ (2*(j+13)*m l^2)

theorem loss_power (j l : ℕ) : Schedule.loss (j+13) l ^ (m l+1) ≤ totalLoss j l := by
  rw [Schedule.loss, ← pow_mul, totalLoss, Nat.cast_pow]
  have ht : (2:ℝ) ≤ T l := by exact_mod_cast two_le_T l
  apply pow_le_pow_right₀ (by linarith)
  calc
    _ ≤ (j+13)*m l*(2*m l) := Nat.mul_le_mul_left _ (by have := m_ge l; omega)
    _ = _ := by ring

theorem permanent (j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r t : ℕ},
    0 < r → ∀ (G : Graphs), Good G → ∀ (P Q : Inputs l r t) (u w f g : Counts l r)
    (y : Fin (size l r t) → Bool),
    P.Valid (T l^j) false y → Q.Valid (T l^j) true y → SideBounds y →
    |signedDiff (high l r t) y| ≤ r →
    ∀ {κ β : ℝ}, 0 ≤ κ → κ ≤ (T l:ℝ)^(j+12) → 0 ≤ β → β ≤ (T l:ℝ)^(j+12) →
    let d := passes (j+13) G P Q u w f g
    d.Arrivals (m l) κ β (E l r) (scale l r) →
    d.permSum (m l) ≤ totalLoss j l * E l r := by
  filter_upwards [eventually_ge_atTop 4096, layout_routing (j+13)] with l hl h
  intro r t hr G hg P Q u w f g y hp hq hs hd κ β hk hk' hb hb' d harr
  have h1 := firstPass (j+13) G P Q u w f g hl hr hg hp hq hs hd
  obtain ⟨hrel,hdom⟩ := h r hr (feed (P.total G) u) (feed (Q.total G) w)
    (feed (fun _ => 0) f) (feed (fun _ => 0) g)
  have hm : 1 ≤ m l := by have := m_ge l; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (loss_power j l)
    ((Nat.cast_nonneg _).trans (r_le_E l r)))
  exact Passes.permanent_le hk hb (by norm_num) (by positivity) (by norm_num) hm
    hrel harr h1 (loss_bound hl hk' hb') hdom

end ExplicitMajority.Pool
