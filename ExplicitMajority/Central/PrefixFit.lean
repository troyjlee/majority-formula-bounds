import ExplicitMajority.Central.Prefixes

/-!
# Exact band descriptions for ordinary main and companion arrivals
-/

namespace ExplicitMajority.Central

open Finset Pool Mixer Routing Global.Reader Global.Scale

variable {r H s l : ℕ} {σ : Graph r} {z z' : ℤ} {u v : Fin (r*H) → ℕ} {a b δ : ℝ}

theorem two_fit (hs : s+1 ≤ 7*T l) (hu : Prefixes σ H s u z) (hv : Prefixes σ H s v z')
    (ha : 0 ≤ a) (hd : (z:ℝ)+z' ≤ δ)
    (hm : (∑ k, ((u k + v k:ℕ):ℝ)) ≤ b) :
    ∃ B : Fin H → Bands r, Fits σ l (fun k => u k + v k) a b δ B := by
  have he := spread_add hu.spread hv.spread
  obtain ⟨p,hp,_,hy⟩ := hu
  obtain ⟨q,hq,_,hw⟩ := hv
  let B := fun e => twoBands s (p e) (q e)
  have hmix (e k) : u (finProdFinEquiv (k,e)) + v (finProdFinEquiv (k,e)) = (B e).mixed σ k :=
    by unfold B; rw [hy, hw, two_mix]
  refine ⟨B, exact_fit _ (fun e f => (he e f).trans hd) ha (fun e => two_valid hs (hp e) (hq e))
    ?_ hmix⟩
  have hc : ∑ e, (B e).charge = ∑ k, ((u k + v k:ℕ):ℝ) := by
    rw [← sum_columns (r := r) (H := H) (fun k => ((u k + v k:ℕ):ℝ))]
    refine sum_congr rfl fun e _ => ?_
    simp only [hmix]
    exact two_charge σ s (p e) (q e)
  rw [hc]
  have ht : (1:ℝ) ≤ (T l:ℝ)^2 := one_le_pow₀ (by
    exact_mod_cast (show 1 ≤ T l by have := two_le_T l; omega))
  have hb : 0 ≤ b := le_trans (by positivity) hm
  exact (hm.trans (le_add_of_nonneg_right ha)).trans (le_mul_of_one_le_left (by positivity) ht)

theorem one_fit (hs : s+1 ≤ 7*T l) (hu : Prefixes σ H s u z) (ha : 0 ≤ a) (hd : (z:ℝ) ≤ δ)
    (hm : (∑ k, (u k:ℝ)) ≤ b) :
    ∃ B : Fin H → Bands r, Fits σ l u a b δ B := by
  simpa only [add_zero] using two_fit hs hu (zero_prefixes σ H s) ha
    (show (z:ℝ)+(0:ℤ) ≤ δ by simpa) (by simpa using hm : (∑ k, ((u k + 0:ℕ):ℝ)) ≤ b)

end ExplicitMajority.Central
