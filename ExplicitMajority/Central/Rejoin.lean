import ExplicitMajority.Central.Spread
import ExplicitMajority.Central.Joint
import ExplicitMajority.Central.Profiles

/-!
# Rejoining an immediate paired band and a delayed prefix

The two inputs use the same walk depth. The delayed prefix is dealt
cyclically with sign-dependent orientation. Its ordinary charge is at
most the arriving mass, even if many lanes are empty.
-/

namespace ExplicitMajority.Central

open Finset Routing Mixer Pool Global.Scale Global.Reader

variable {r η s w l : ℕ}

def delayed (σ : Graph r) (η s : ℕ) (d : Fin r → ℕ) (h : Bool) (k : Fin (r*2^η)) :=
  cyclic σ s d (residue h (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1

def rejoin (σ : Graph r) (η s w : ℕ) (A F : Fin (r*2^η) → ℤ) (d : Fin r → ℕ) (h : Bool)
    (k : Fin (r*2^η)) :=
  pile (parallel (2^η) (rowPerm σ s)) 0 w A F h k + delayed σ η s d h k

def sources (s w : ℕ) (A F : Fin (r*2^η) → ℤ) (a f : ℤ) (d : Fin r → ℕ)
    (h : Bool) (e : Fin (2^η)) :=
  joint s w h (sectionAt A e) (sectionAt F e) a f (piece d (residue h e))

theorem sources_mix (σ : Graph r) (s w : ℕ) (A F : Fin (r*2^η) → ℤ) (a f : ℤ)
    (d : Fin r → ℕ) (h : Bool) (e : Fin (2^η)) (k : Fin r) :
    rejoin σ η s w A F d h (finProdFinEquiv (k,e)) = (sources s w A F a f d h e).mixed σ k := by
  rw [rejoin, sources, joint_mixed, parallel_pile, delayed, Equiv.symm_apply_apply]
  rfl

theorem sum_columns {H : ℕ} (g : Fin (r*H) → ℝ) :
    ∑ e : Fin H, ∑ k : Fin r, g (finProdFinEquiv (k,e)) = ∑ k, g k := by
  rw [sum_comm, ← finProdFinEquiv.sum_comp g, Fintype.sum_prod_type]

theorem sources_charge (σ : Graph r) (s w : ℕ) (A F : Fin (r*2^η) → ℤ) (a f : ℤ)
    (d : Fin r → ℕ) (h : Bool) :
    ∑ e, (sources s w A F a f d h e).charge ≤
      (∑ k, (rejoin σ η s w A F d h k:ℝ)) + ∑ k, (bandDev 0 w (A k) (F k) a f:ℝ) := by
  rw [← sum_columns (r := r) (H := 2^η) (fun k => (rejoin σ η s w A F d h k:ℝ)),
    ← sum_columns (r := r) (H := 2^η) (fun k => (bandDev 0 w (A k) (F k) a f:ℝ)),
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  refine (joint_charge s w h (sectionAt A e) (sectionAt F e) a f (piece d (residue h e))).trans
    (add_le_add ?_ le_rfl)
  have he : ∑ k, (piece d (residue h e) k:ℝ) =
      ∑ k, (delayed σ η s d h (finProdFinEquiv (k,e)):ℝ) := by
    simp only [delayed, Equiv.symm_apply_apply, ← Nat.cast_sum, cyclic_sum]
    rfl
  rw [he]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (Nat.le_add_left _ _)

theorem rejoin_fits (σ : Graph r) (hs : s+1 ≤ 7*T l) (hw : w ≤ 2^s)
    (A F : Fin (r*2^η) → ℤ) (a f : ℤ) (d : Fin r → ℕ) (hd : ∀ j, d j ≤ 2^s) (h : Bool)
    (ha : Close (r := r) (H := 2^η) A (2*r)) (hf : Close (r := r) (H := 2^η) F (2*r))
    {δ u b : ℝ} (hδ : 9*r ≤ δ) (hu : 0 ≤ u)
    (hc : (∑ k, (rejoin σ η s w A F d h k:ℝ)) + ∑ k, (bandDev 0 w (A k) (F k) a f:ℝ) ≤
      (T l:ℝ)^2 * (b+u)) :
    Fits σ l (rejoin σ η s w A F d h) u b δ (sources s w A F a f d h) := by
  refine exact_fit _ ?_ hu ?_ ((sources_charge σ s w A F a f d h).trans hc)
    (sources_mix σ s w A F a f d h)
  · have he := spread_add (mixed_spread w h (rowPerm σ s) ha hf)
      (cyclic_spread (η := η) σ s d h)
    exact fun e f => (he e f).trans (by linarith)
  · intro e
    exact joint_valid h _ _ _ _ hs hw fun k => (piece_bound d (residue h e) k).trans (hd k)

end ExplicitMajority.Central
