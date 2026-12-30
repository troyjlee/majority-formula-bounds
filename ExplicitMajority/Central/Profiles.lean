import ExplicitMajority.Central.Bands

/-!
# From band descriptions and corner distances to arrival bounds

A lane may use a repeated representative in place of the actual rows.
Only its raw squared discrepancy is charged. For an exact description
that term is zero.
-/

namespace ExplicitMajority.Central

open Finset Routing Mixer Global.Scale

variable {l r H : ℕ} {σ : Fin 3 → Equiv.Perm (Fin r)} {y : Fin (r*H) → ℕ}
  {a b δ : ℝ}

structure Fits (σ : Fin 3 → Equiv.Perm (Fin r)) (l : ℕ) (y : Fin (r*H) → ℕ)
    (a b δ : ℝ) (B : Fin H → Bands r) : Prop where
  spread : Spread y δ
  valid (e) : (B e).Valid l
  charge : (∑ e, (B e).charge) ≤ (T l:ℝ)^2 * (b + a)
  errors : (∑ e, ∑ k, (lane y e k - (B e).mixed σ k)^2) ≤ a

theorem exact_fit (B : Fin H → Bands r) (hs : Spread y δ) (ha : 0 ≤ a)
    (hv : ∀ e, (B e).Valid l)
    (hc : (∑ e, (B e).charge) ≤ (T l:ℝ)^2 * (b + a))
    (he : ∀ e k, y (finProdFinEquiv (k,e)) = (B e).mixed σ k) :
    Fits σ l y a b δ B :=
  ⟨hs, hv, hc, by simpa [lane, he]⟩

theorem within {B : Fin H → Bands r} (ht : (4096:ℝ) ≤ T l)
    (hs : Spectral σ) (hf : Fits σ l y a b δ B) :
    (∑ e, variance (lane y e)) ≤ 2*(T l:ℝ)^11 * (b+a) + 2*a := by
  let z (e : Fin H) := fun k => ((B e).mixed σ k:ℝ)
  have h (e : Fin H) : variance (lane y e) ≤
      2 * (T l:ℝ)^9 * (B e).charge + 2 * ∑ k, (lane y e k - z e k)^2 := by
    refine (perturb (lane y e) (z e)).trans (add_le_add ?_ le_rfl)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((B e).mix σ hs ht (hf.valid e)) (by norm_num)
  refine (sum_le_sum (fun e _ => h e)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hf.errors (by norm_num))
  refine (mul_le_mul_of_nonneg_left hf.charge (by positivity : (0:ℝ) ≤ 2*(T l:ℝ)^9)).trans_eq ?_
  ring

theorem from_lanes {B : Fin H → Bands r} (ht : (4096:ℝ) ≤ T l)
    (hr : 0 < r) (hs : Spectral σ) (hg : (H:ℝ)*δ^2/r ≤ a)
    (hf : Fits σ l y a b δ B) :
    sqDev y (meanQ y) ≤ 2*(T l:ℝ)^11 * (b+a) + 3*a := by
  refine (across hr hf.spread).trans ((add_le_add (within ht hs hf) hg).trans_eq ?_)
  ring

theorem pair_bound (j : ℕ) (ht : (4096:ℝ) ≤ T l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u v : ℝ} (hu : u ≤ 2*(T l:ℝ)^11 * (b+a) + 3*a)
    (hv : v ≤ 2*(T l:ℝ)^11 * (b+a) + 3*a) :
    u + v ≤ (T l:ℝ)^(j+12)*b + (T l:ℝ)^(j+12)*a := by
  have ht' : (1:ℝ) ≤ T l := by linarith
  have h : 4*(T l:ℝ)^11 + 6 ≤ (T l:ℝ)^(j+12) := by
    refine le_trans ?_ (pow_le_pow_right₀ ht' (by omega : 12 ≤ j+12))
    rw [pow_succ _ 11]
    nlinarith [one_le_pow₀ ht' (n := 11)]
  rw [← mul_add]
  linarith [mul_le_mul_of_nonneg_right h (add_nonneg hb ha)]

end ExplicitMajority.Central
