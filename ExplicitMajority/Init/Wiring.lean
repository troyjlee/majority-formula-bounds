import ExplicitMajority.Init.Budget

/-!
# The initialization lemma

Two local sorting layers are enough at the chosen scales. The output is a
pair of sorted lists of height p in each column. Both signs satisfy the strict
charge budget. The constants in the cost estimate are uniform in the number
of baselines and in the graph.
-/

namespace ExplicitMajority.Init

open Global Global.Scale Formula Mixer Filter

/-- A single type of r lists on each sign, with no other levels. -/
def Budget (l r : ℕ) (y : Fin (2*(Side.P₀ l*r)) → Bool) : Prop :=
  (∃ a : Fin r → ℕ, (∀ j, a j ≤ 2*Side.P₀ l) ∧ y = sorted (Side.P₀ l) r a) ∧
  lowOnes (sign (Side.P₀ l) r) y < r*Side.A l ∧
  highZeros (sign (Side.P₀ l) r) y < r*Side.A l

def wiring (l : ℕ) {r : ℕ} (σ : Reader.Graph r) :=
  sort (Side.P₀ l) (rowPerm σ (Nat.clog 2 (2*Side.P₀ l)))

theorem sound : ∀ᶠ l in atTop, ∀ r : ℕ, 0 < r → ∀ σ : Reader.Graph r, Spectral σ →
    ∀ x : Fin (2*(Side.P₀ l*r)) → Bool, weight x = Side.P₀ l*r ∨ weight x+1 = Side.P₀ l*r →
      let y := fun w => (wiring l σ w).eval x
      Budget l r y ∧ signedDiff (sign (Side.P₀ l) r) y = (weight x:ℤ) - ↑(Side.P₀ l*r) := by
  filter_upwards [room] with l h
  intro r hr σ hs x hx y
  let π := rowPerm σ (Nat.clog 2 (2*Side.P₀ l))
  have hu := low_le_half σ hs x hr (by omega) h.1
  have he : signedDiff (sign (Side.P₀ l) r) y = (weight x:ℤ) - ↑(Side.P₀ l*r) := signed π x
  have hA := h.2.trans_le (Nat.le_mul_of_pos_left _ hr)
  change 2 * lowOnes (sign (Side.P₀ l) r) y ≤ r * Side.A l at hu
  refine ⟨⟨⟨arrive _ π x, arrive_le π x, eval_sort π x⟩, by omega, ?_⟩, he⟩
  unfold signedDiff at he
  omega

private theorem charge_le {α : Type} (f : Formula α) (w : α → ℕ) {c : ℝ}
    (h : ∀ i, (w i:ℝ) ≤ c) : ((f.charge w:ℕ):ℝ) ≤ f.leaves * c := by
  induction f with
  | var i => simpa using h i
  | const => simp
  | and _ _ ha hb | or _ _ ha hb =>
    simp only [charge, leaves, Nat.cast_add, add_mul]
    exact add_le_add ha hb

theorem leaf_cost : ∀ᶠ n in atTop, ∀ r : ℕ, ∀ σ : Reader.Graph r,
    (∑ w, ((wiring (L n) σ w).leaves : ℝ)) ≤
      (B n:ℝ)^51 * ↑(Side.P₀ (L n)*r) := by
  obtain ⟨C,hC,h⟩ := leaves_thresholdGate_le
  filter_upwards [L_atTop.eventually (eventually_ge_atTop 4096),
    B_atTop.eventually (eventually_ge_atTop ⌈C⌉₊)] with n hl hB
  intro r σ
  let p := Side.P₀ (L n)
  let b := (B n:ℝ)
  let π := rowPerm σ (Nat.clog 2 (2*p))
  have h1 : 1 ≤ (2*p:ℕ) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h2 : 2*p ≤ B n^4 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (B_ge_two n) ((Side.sizes hl).2.2.2.1.trans (Side.sizes hl).2.2.2.2)
  have hg : (((2*p:ℕ):ℝ))^γ ≤ (b^4)^6 := by
    have he : 1 ≤ ((2*p:ℕ):ℝ) := by exact_mod_cast h1
    apply (Real.rpow_le_rpow_of_exponent_le he
      (show γ ≤ ((6:ℕ):ℝ) by push_cast; linarith [gamma_bounds.2])).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by unfold b; exact_mod_cast h2) _
  have hCb : C ≤ b := (Nat.le_ceil _).trans (by unfold b; exact_mod_cast hB)
  have gate (k : ℕ) : ((thresholdGate (2*p) k).leaves:ℝ) ≤ b^25 := by
    apply (h _ _).trans
    apply (mul_le_mul hCb hg (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have row (w : Fin (2*(p*r))) : ((sort p π w).leaves:ℝ) ≤ b^50 := by
    simp only [sort, leaves_subst]
    refine (charge_le _ _ (c := b^25) ?_).trans ?_
    · intro i
      rw [incoming, leaves_rename]
      exact gate _
    · exact (mul_le_mul_of_nonneg_right (gate _) (by positivity)).trans_eq (by ring)
  apply (Finset.sum_le_card_nsmul _ _ (b^50) (fun w _ => row w)).trans
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hb : 2 ≤ b := by unfold b; exact_mod_cast B_ge_two n
  calc
    _ ≤ (b * ((p*r : ℕ):ℝ)) * b^50 := by gcongr
    _ = _ := by change _ = b^51 * ↑(p*r); ring

theorem initialization (graph : ∀ r : ℕ, Reader.Graph r)
    (hs : ∀ r, 0 < r → Spectral (graph r)) :
    ∀ᶠ n in atTop, ∀ t : ℕ,
    let P := Side.params n
    let r := P.B ^ t
    let init := wiring (L n) (graph r)
    (∀ x : Fin (2*P.cap t) → Bool, weight x = P.cap t ∨ weight x+1 = P.cap t →
      Budget (L n) r (fun w => (init w).eval x) ∧
      signedDiff (sign P.P₀ r) (fun w => (init w).eval x) = (weight x:ℤ) - ↑(P.cap t)) ∧
    (∑ w, ((init w).leaves:ℝ)) ≤ (P.B:ℝ)^51 * P.cap t := by
  filter_upwards [L_atTop.eventually sound, leaf_cost] with n hn hc
  intro t P r init
  have hr : 0 < r := Nat.pow_pos (by have := P.two_le_B; omega)
  exact ⟨hn r hr (graph r) (hs r hr), hc r (graph r)⟩

end ExplicitMajority.Init
