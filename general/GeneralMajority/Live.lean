import GeneralMajority.Index

/-! # Live tests on short blocks -/

namespace Strong
open Majority Majority.SmallFormulas Majority.TinyTests Complexity Finset
noncomputable section
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  {p q γ a η : ℝ} {m : ℕ} {t : α → BoolFn ι} {l : List α}

/-- A convenient consequence of the Fourier coefficient in a top monomial. -/
theorem dc_influence (f : BoolFn ι) (h : 1 ≤ degree f) :
    1 ≤ (4:ℝ)^degree f * totalInfluence f := by
  obtain ⟨S,hS,coef⟩ := exists_large_coeff h
  have he : (∑ i, Cube.influence (toReal f) i) = totalInfluence f / 4 := by
    simp only [totalInfluence,sensitivity_eq_sum,Law.ex_sum,sum_div,← Law.ex_div_const]
    refine sum_congr rfl fun i _ => Law.ex_congr _ fun x => ?_
    cases e : f x <;> cases e' : f (flipAt i x) <;> norm_num [toReal,e,e']
  refine coef.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ #S * Cube.coeff (toReal f) S ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (show 1 ≤ #S by omega))
    _ ≤ ∑ i, Cube.influence (toReal f) i := by
      rw [Cube.sum_influence]
      exact single_le_sum (f := fun T => #T * Cube.coeff (toReal f) T ^ 2)
        (fun _ _ => by positivity) (mem_univ S)
    _ ≤ _ := by linarith [totalInfluence_nonneg f]

/-- Interpolate between influence and the exponential moment by splitting
at degree d with q 16^d = 1. -/
theorem dc_split (hq : 0 < q) (m : ℕ) (f : BoolFn ι) :
    dc f ≤ totalInfluence f/q + q^m*(256^(m+2) : ℝ)^degree f := by
  have hI := totalInfluence_nonneg f
  rw [dc_eq]
  split_ifs with hd
  · let d := degree f
    rcases le_total (q*16^d) 1 with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ hq]
      have h₁ := mul_le_mul_of_nonneg_left (dc_influence f hd) (by positivity : 0 ≤ (4:ℝ)^d*q)
      have eq : (4:ℝ)^d*4^d = 16^d := by rw [← mul_pow]; norm_num
      change 4^d*q ≤ totalInfluence f
      change 4^d*q*1 ≤ 4^d*q*(4^d*totalInfluence f) at h₁
      linarith only [h₁,mul_le_mul_of_nonneg_right h hI,congrArg (fun z => q*z*totalInfluence f) eq]
    · apply le_add_of_nonneg_of_le (by positivity)
      calc
        _ ≤ (q*16^d)^m * (4:ℝ)^d := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h)
        _ ≤ _ := by
          rw [mul_pow,mul_assoc,← pow_mul, Nat.mul_comm d m,pow_mul,← mul_pow]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          rw [pow_add]
          gcongr <;> norm_num
  · positivity

theorem young_live {I M : ℝ} (hq : 0 < q) (ha : 0 < a) (e : η = (a*q)^2)
    (bound : I^2 ≤ 4*M) : I/q ≤ a + a/η * M := by
  rw [e]
  field_simp
  nlinarith only [sq_nonneg (I-2*a*q),bound]

def radius (m : ℕ) := (C m)⁻¹^2/2
theorem radius_pos (m : ℕ) : 0 < radius m := by have := C_pos m; unfold radius; positivity

theorem short_live (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (he : a = q^m)
    (e : η = (a*q)^2) (small : ∑ₗ i ∈ l, p^2 * L (t i) ≤ 2 * radius m) :
    ((ℛ ι p).ex fun ρ => (live (fun i => t i ↾ ρ) l : ℝ)) ≤
      6*a + 2*(a/η)*p^2*(∑ₗ i ∈ l, Φ (t i)) := by
  have ha : 0 < a := he ▸ pow_pos hq m
  refine (random_labels (B := 3*a+a/η*(p^2*(∑ₗ i ∈ l, Φ (t i)))) (fun c => ?_)).trans_eq (by ring)
  let f := label t l c
  rw [List.sum_map_mul_left] at small
  have size : p^2*L f ≤ (C m)⁻¹^2 :=
    (mul_le_mul_of_nonneg_left (L_comp_index_le (t := t) l c) (sq_nonneg p)).trans
      (small.trans_eq (by unfold radius; ring))
  have inf : p*totalInfluence f/q ≤ a+a/η*(p^2*(∑ₗ i ∈ l, Φ (t i))) := by
    apply young_live hq ha e
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (label_sq t l c) (sq_nonneg p)]
  refine (Law.ex_mono _ fun ρ => dc_split hq m (f ↾ ρ)).trans ?_
  rw [Law.ex_add,Law.ex_div_const,ex_totalInfluence_restrict hp.le hp1,Law.ex_const_mul,← he]
  linarith only [inf,mul_le_mul_of_nonneg_left (exponential hp.le hp1 size) ha.le]

theorem packed_live (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (he : a = q^m)
    (e : η = (a*q)^2) (light : ∀ i ∈ l, p^2*L (t i) ≤ radius m) :
    ((ℛ ι p).ex fun ρ => (live (fun i => t i ↾ ρ) l : ℝ)) ≤
      6*a + 6*a/radius m * (∑ₗ i ∈ l, p^2*L (t i)) +
      2*(a/η)*p^2*(∑ₗ i ∈ l, Φ (t i)) := by
  let G := fun s : List α => ((ℛ ι p).ex fun ρ => (live (fun i => t i ↾ ρ) s : ℝ)) -
    2*(a/η)*p^2*(∑ₗ i ∈ s, Φ (t i))
  have ha : 0 < a := he ▸ pow_pos hq m
  rw [← sub_le_iff_le_add]
  change G l ≤ _
  refine (tinyTest% le_of_short) (radius_pos m)
    (by positivity) (fun _ => by positivity) ?_ light ?_
  · intro l₁ l₂
    have h := Law.ex_mono (ℛ ι p) (φ := fun ρ => (live (fun i => t i ↾ ρ) (l₁++l₂):ℝ))
      (ψ := fun ρ => (live (fun i => t i ↾ ρ) l₁:ℝ) + live (fun i => t i ↾ ρ) l₂)
      (fun ρ => by exact_mod_cast live_append_le (t := fun i => t i ↾ ρ) l₁ l₂)
    rw [Law.ex_add] at h
    unfold G; rw [List.map_append,List.sum_append]; linarith only [h]
  · exact fun s _ size => sub_le_iff_le_add.mpr (short_live hp hp1 hq he e size)


/-- At the lower cut, the power threshold on the tiny tests is chosen so
that the whole block has normalized influence of order γ³. -/
def liveCost (k : ℕ) : ℝ := 2*(64*(8*C (2*(k+1))) + 2*(2*C₁)^3)

theorem tiny_live {k : ℕ} {τ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hg : 0 < γ)
    (hg' : C₁ * (2*γ) ≤ 1) (ht : 0 < τ) (budget : τ^k * γ^2 ≤ γ^(6*(k+1)))
    (tiny : ∀ i ∈ l, p^2 * L (t i) ≤ τ) (small : ∑ₗ i ∈ l, p^2 * L (t i) ≤ 2 * γ^2) :
    ((ℛ ι p).ex fun ρ => (live (fun i => t i ↾ ρ) l : ℝ)) ≤ liveCost k * γ^3 := by
  let n := 2*(k+1)
  have hn : n ≠ 0 := by unfold n; omega
  have hc := C_pos n
  have aux : (∑ₗ i ∈ l, (p^2 * L (t i))^(k+1)) ≤ 2 * γ^(6*(k+1)) := by
    calc _ ≤ τ^k * (∑ₗ i ∈ l, p^2 * L (t i)) := by
            rw [← List.sum_map_mul_left]
            exact List.sum_le_sum fun i hi => by rw [pow_succ]; gcongr; exact tiny i hi
      _ ≤ τ^k * (2 * γ^2) := by gcongr
      _ ≤ _ := by linarith
  unfold liveCost
  rw [mul_assoc]
  apply random_labels
  intro c
  have inf : p * totalInfluence (label t l c) ≤ 8*C n * γ^3 := by
    refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
    refine (label_high (Nat.succ_pos k) t l c p).trans ?_
    calc _ ≤ 2*(2*C n)^n * (2 * γ^(6*(k+1))) := mul_le_mul_of_nonneg_left aux (by positivity)
      _ = 4 * (2*C n*γ^3)^n := by
        rw [show 6*(k+1) = 3*n by unfold n; omega,pow_mul γ,mul_pow (2*C n)]; ring
      _ ≤ (4:ℝ)^n * (2*C n*γ^3)^n := by
        gcongr; exact le_self_pow₀ (by norm_num) hn
      _ = _ := by rw [← mul_pow]; congr 1; ring
  have size : p^2 * L (label t l c) ≤ (2*γ)^2 := by
    rw [List.sum_map_mul_left] at small
    apply (mul_le_mul_of_nonneg_left (L_comp_index_le (t := t) l c) (sq_nonneg p)).trans
    linarith [sq_nonneg γ]
  have h := (tinyTest% ex_degreeCost_le) hp.le hp1 (by positivity) hg' size
  apply h.trans
  change _ ≤ (64*(8*C n) + 2*(2*C₁)^3) * γ^3
  linarith only [inf]

end
end Strong
