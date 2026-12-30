import ExplicitMajority.Central.Deal

/-!
# Variance of the cyclic deal, on either sign

The permutation depends only on the quotient row. All lanes use the
same walk. Reversing the residue labels preserves the variance.
-/

namespace ExplicitMajority.Central

open Finset Pool Mixer Routing Global.Reader

variable {n r η s lo hi : ℕ}

noncomputable def centered (y : Fin n → ℕ) := sqDev y (meanQ y)

theorem centered_eq (y : Fin n → ℕ) :
    centered y = variation y (∑ i, y i) := by
  rw [centered, sqDev, meanQ_cast, Fintype.card_fin, variation, Nat.cast_sum]

theorem centered_relabel (e : Fin n ≃ Fin r) (f : Fin n → ℕ) (g : Fin r → ℕ)
    (he : ∀ i, f i = g (e i)) :
    centered f = centered g ∧ (∑ i, f i) = ∑ j, g j := by
  have h : (∑ i, f i) = ∑ j, g j := by simp only [he, Equiv.sum_comp e g]
  refine ⟨?_,h⟩
  have hn : n = r := by simpa using Fintype.card_congr e
  rw [centered_eq, centered_eq, h, variation, variation]
  simp only [he, show (n:ℝ) = r by exact_mod_cast hn]
  exact e.sum_comp (fun j => ((g j:ℝ) - (∑ j, g j:ℕ)/r)^2)

def mixerWalk (σ : Graph r) (η s q : ℕ) := rowPerm σ s (q / 2^η)

theorem idle_walk {r : ℕ} (k : ℕ) (b : Bool) (i : Fin 3) (t : ℕ) :
    walkL (w := r) (fun _ => Equiv.refl _) b i k t = Equiv.refl _ := by
  induction k generalizing b i with
  | zero => rfl
  | succ k ih => rw [walkL, ih]; cases b <;> rfl

theorem mixerWalk_eq (σ : Graph r) (η s : ℕ) :
    mixerWalk σ η s = twoResPerm (fun _ => Equiv.refl _) σ η s := by
  funext q
  rw [twoResPerm, rowPerm, rowPerm, idle_walk]
  rfl

theorem deal_variance (e : Fin n ≃ Fin r) (hr : 0 < r) {σ : Graph r} (hs : Spectral σ)
    {row : ℕ → ℕ} (hrow : ∀ q, lo ≤ q → q < hi → row q = q-lo)
    (hsize : hi-lo ≤ 2^(η+s)) (A : Fin n → ℤ) (h : Bool) :
    let y := pile (deal e (Nat.two_pow_pos η) (mixerWalk σ η s) row) lo hi A (fun _ => 0) h
    centered y ≤ (144*((s:ℝ)+1)^5 + 1) * ∑ k, (y k:ℝ) := by
  intro y
  let π := mixerWalk σ η s
  let a := lengths e lo hi A h
  let φ := (orient r (2^η) h).symm.trans finProdFinEquiv
  have hd (k) : y k = fine π (2^η) a (φ k) := by
    obtain ⟨⟨j,b⟩,rfl⟩ := (orient r (2^η) h).surjective k
    simp only [φ, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact pile_fine e _ π hrow A h j b
  obtain ⟨hv,ht⟩ := centered_relabel φ y _ hd
  rw [hv, centered_eq, ← Nat.cast_sum, ht, sum_fine π (Nat.two_pow_pos η) a]
  unfold π
  rw [mixerWalk_eq]
  exact fine_variance _ _ a hr hs fun j =>
    (Nat.sub_le_sub_right (min_le_right _ _) _).trans hsize

end ExplicitMajority.Central
