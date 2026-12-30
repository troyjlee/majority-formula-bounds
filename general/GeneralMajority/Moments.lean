import Majority.SmallFormulas

/-! # Uniform moment bounds of arbitrary fixed order

The cutoff is allowed to depend on the moment order. All estimates are
uniform in the number of variables. -/
namespace Strong
open Majority Majority.SmallFormulas Complexity Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p b : ℝ} {g : BoolFn ι} {r : ℕ}

/-- Reciprocal radius of the small-formula estimate. -/
def C (r : ℕ) : ℝ := 2^15 * 256^(r+2)

theorem C_one (r : ℕ) : 1 ≤ C r :=
  one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2^15) (one_le_pow₀ (by norm_num))

@[bound] theorem C_pos (r : ℕ) : 0 < C r := one_pos.trans_le (C_one _)

theorem exponential (hp : 0 ≤ p) (hp1 : p ≤ 1) (small : p^2 * L g ≤ (C r)⁻¹ ^ 2) :
    ((ℛ ι p).ex fun ρ => (256^(r+2) : ℝ)^degree (g ↾ ρ)) ≤ 2 := by
  let a : ℝ := 256^(r+2)
  let D := fun ρ => degree (g ↾ ρ)
  have eq : ((ℛ ι p).ex fun ρ => a^D ρ) =
      ∑ j ∈ range (Fintype.card ι + 1), a^j * (ℛ ι p).pr fun ρ => D ρ = j := by
    simp only [Law.pr_eq,← Law.ex_const_mul,← Law.ex_sum]
    refine Law.ex_congr _ fun ρ => ?_
    have h : D ρ < Fintype.card ι + 1 :=
      Nat.lt_succ_of_le (degree_le_iff.2 (Cube.degreeLE_card (toReal (g ↾ ρ))))
    simp [h]
  have hC := C_pos r
  apply eq.trans_le
  calc
    _ ≤ ∑ j ∈ range (Fintype.card ι + 1), (1/2:ℝ)^j := by
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (pr_degree_eq_le hp hp1 (by positivity) small j)
        (pow_nonneg (show 0 ≤ a by unfold a; positivity) _)).trans_eq ?_
      rw [← mul_pow]
      congr 1
      unfold a C
      field_simp
      <;> ring
    _ ≤ 2 := by
      simpa using Real.sum_pow_le_two_mul_pow (s := range (Fintype.card ι + 1)) (m := 0) (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (fun j _ => Nat.zero_le j)

theorem small_moment (hp : 0 ≤ p) (hp1 : p ≤ 1) (small : p^2 * L g ≤ (C r)⁻¹ ^ 2)
    {k : ℕ} (hk : k ≤ r+2) :
    ((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ)^k) ≤ 2 := by
  refine (Law.ex_mono _ fun ρ => ?_).trans (exponential hp hp1 small)
  rw [pow_right_comm]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (L_le_pow_degree _) k).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk)

/-- Two-stage restriction. A nontrivial second stage must keep two variables. -/
theorem small_tail (hp : 0 < p) (hp1 : p ≤ 1) (small : p^2 * L g ≤ (C r)⁻¹ ^ 2) :
    ((ℛ ι p).ex fun ρ => if 2 ≤ L (g ↾ ρ) then (L (g ↾ ρ) : ℝ)^r else 0) ≤
      2*(C r)^2*(p^2 * L g) := by
  have hC := C_pos r
  by_cases hn : L g = 0
  · refine Law.ex_le_const _ fun ρ => ?_
    have h := L_restrict_le g ρ
    rw [hn,Nat.cast_zero] at h
    have no : ¬ 2 ≤ L (g ↾ ρ) := by exact_mod_cast (show ¬ (2:ℝ) ≤ L (g ↾ ρ) by linarith)
    simp [hn,no]
  have one : (1:ℝ) ≤ L g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  let q : ℝ := C r * p * √(L g)
  have q0 : 0 < q := by unfold q; positivity
  have eq : q^2 = C r ^ 2 * (p^2 * L g) := by
    unfold q; rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_assoc]
  have q1 : q ≤ 1 := by
    have h : q^2 ≤ 1 := eq.trans_le ((mul_le_mul_of_nonneg_left small (sq_nonneg _)).trans_eq
      (by field_simp))
    nlinarith
  have v : p/q ≤ 1 := by
    rw [div_le_one q0]
    exact (le_mul_of_one_le_left hp.le (C_one r)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr one))
  have size : (p/q)^2*L g ≤ (C r)⁻¹^2 := by
    rw [div_pow,eq]; exact le_of_eq (by field_simp)
  have stage (h : BoolFn ι) :
      ((ℛ ι q).ex fun ρ => if 2 ≤ L (h ↾ ρ) then (L (h ↾ ρ) : ℝ)^r else 0) ≤
        (L h:ℝ)^(r+2)*q^2 := by
    rw [pow_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pr_le_card_relevant q0.le q1 h 2) (by positivity))
    rw [Law.pr_eq,← Law.ex_const_mul]
    refine Law.ex_mono _ fun ρ => ?_
    by_cases hx : 2 ≤ L (h ↾ ρ)
    · simpa [hx,two_le_card_relevant hx] using pow_le_pow_left₀ (Nat.cast_nonneg _) (L_restrict_le h ρ) r
    · rw [if_neg hx]; split <;> positivity
  rw [mul_assoc,← eq]
  conv_lhs => rw [← div_mul_cancel₀ p q0.ne',
    ex_restrict_mul (by positivity) v q0.le q1 g (fun h => if 2 ≤ L h then (L h : ℝ)^r else 0)]
  refine (Law.ex_mono _ fun ρ => stage _).trans ?_
  rw [Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_right (small_moment (by positivity) v size le_rfl) (sq_nonneg _)


def normL (p : ℝ) (r : ℕ) (g : BoolFn ι) : ℝ :=
  ((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ)^r) ^ (r : ℝ)⁻¹

theorem norm_iff (hr : r ≠ 0) (hb : 0 ≤ b) :
    normL p r g ≤ b ↔ ((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ)^r) ≤ b^r := by
  have hn := (ℛ ι p).ex_nonneg (fun ρ => (L (g ↾ ρ) : ℝ)^r) (fun _ => by positivity)
  unfold normL
  constructor
  · intro h
    simpa only [Real.rpow_inv_natCast_pow hn hr] using pow_le_pow_left₀ (by positivity) h r
  · intro h
    simpa only [Real.pow_rpow_inv_natCast hb hr] using Real.rpow_le_rpow hn h (inv_nonneg.mpr (Nat.cast_nonneg r))

theorem measure_norm (p : ℝ) (hr : r ≠ 0) : IsMeasure (normL p r : BoolFn ι → ℝ) where
  const b := by
    have e (ρ : Restriction ι) : (L ((fun _ => b) ↾ ρ) : ℝ) = 0 := isMeasure_L.const _
    simp [normL,e,zero_pow hr,Real.zero_rpow,hr]
  not f := by
    unfold normL
    exact congrArg (· ^ (r:ℝ)⁻¹) (Law.ex_congr _ fun ρ => congrArg (· ^ r) (isMeasure_L.not (f ↾ ρ)))
  and_le f h := by
    have hs := (ℛ ι p).minkowski (fun ρ => L (f ↾ ρ)) (fun ρ => L (h ↾ ρ))
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr : (1:ℝ) ≤ r)
    have single (j : ℕ) : |(j:ℝ)| = j := abs_of_nonneg (by positivity)
    have pair (i j : ℕ) : |(i:ℝ)+j| = i+j := abs_of_nonneg (by positivity)
    simp only [Real.rpow_natCast,one_div,single,pair] at hs
    apply le_trans _ hs
    exact Real.rpow_le_rpow (Law.ex_nonneg _ _ fun _ => by positivity)
      (Law.ex_mono _ fun ρ => pow_le_pow_left₀ (Nat.cast_nonneg _) (isMeasure_L.and_le (f ↾ ρ) (h ↾ ρ)) r)
      (by positivity)

def M (r : ℕ) := 64 * C r ^ 2
theorem M_one (r : ℕ) : 1 ≤ M r :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (C_one r))

theorem size_path {ms : List (Member ι)} {l : ℝ}
    (total : (ms.map fun m => (m.formula.size:ℝ)).sum ≤ l) (b : Bool) :
    (L (path ms fun _ => b) : ℝ) ≤ l := by
  refine (isMeasure_L.decisionList_le_sum _ _).trans ?_
  rw [isMeasure_L.const,zero_add]
  exact (List.sum_le_sum fun m _ => Member.L_test_le m).trans total

theorem large_moment (hp : 0 < p) (hp1 : p ≤ 1) (hr : r ≠ 0)
    (large : (C r)⁻¹ ^ 2 ≤ p^2 * L g) :
    ((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ)^r) ≤ (M r * (p^2 * L g))^r := by
  have hC := C_pos r
  have hm := M_one r
  let l := 1/(2*(C r*p)^2)
  have hl : 0 < l := by unfold l; positivity
  have sm : p^2 * (2*l) = (C r)⁻¹^2 := by unfold l; field_simp
  rw [← norm_iff hr (by positivity)]
  have e : M r * (p^2 * L g) = 8*(4/l)*L g := by unfold l M; field_simp; ring
  rw [e]
  rcases le_or_gt l 1 with hlo | hlo
  · have h : normL p r g ≤ L g := (norm_iff hr (Nat.cast_nonneg _)).mpr
      (Law.ex_le_const _ fun ρ => pow_le_pow_left₀ (by positivity) (L_restrict_le g ρ) r)
    exact h.trans (le_mul_of_one_le_left (by positivity) (by
      linarith [(one_le_div hl).mpr (show l ≤ 4 by linarith)]))
  have hbig : l < L g := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    rw [← sm] at large
    linarith [mul_pos (sq_pos_of_pos hp) hl]
  obtain ⟨F,hF,hsize⟩ := exists_smallest_formula g
  rw [← hsize,← hF]
  have zero (U : DeMorganFormula ι) : sumMaximal l (fun _ => 0) U = 0 := by
    induction U <;> simp [sumMaximal, *]
  have hh := measure_norm (ι := ι) p hr
  rw [← hsize] at hbig
  refine (le_of_segments (G := normL p r) (w := fun _ => 0) (B := 4) hlo.le
    (hh.const _).le (fun c f h => by linarith [hh.gate_le c f h]) ?_ hbig).trans_eq (by simp [zero])
  intro ms f _ total
  have low (b : Bool) : normL p r (path ms fun _ => b) ≤ 2 := by
    rw [norm_iff hr zero_le_two]
    exact (small_moment hp.le hp1 ((mul_le_mul_of_nonneg_left (size_path total b)
      (sq_nonneg p)).trans_eq sm) (by omega)).trans (le_self_pow₀ one_le_two hr)
  refine (hh.decisionList_le ms f).trans ?_
  rw [List.sum_map_zero]
  linarith [low true,low false]

theorem moment (hp : 0 < p) (hp1 : p ≤ 1) (hr : r ≠ 0) (hb : 1 ≤ b)
    (size : p^2 * L g ≤ b) :
    ((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ)^r) ≤ (M r*b)^r := by
  have hC := C_one r
  have hm := M_one r
  rcases le_total (p^2 * L g) ((C r)⁻¹^2) with h|h
  · refine (small_moment hp.le hp1 h (by omega)).trans ?_
    exact (le_self_pow₀ one_le_two hr).trans (pow_le_pow_left₀ zero_le_two
      ((show 2 ≤ M r by unfold M; linarith [one_le_pow₀ (n := 2) hC]).trans
        (le_mul_of_one_le_right (by positivity) hb)) r)
  · exact (large_moment hp hp1 hr h).trans (by gcongr)


/-- Free coordinates independently thin a sensitive star. Jensen transfers
the moment of the restricted formula size back to the unrestricted star. -/
theorem sensitivity_moment (k : ℕ) (hk : 0 < k) (g : BoolFn ι) :
    ((unif (ι → Bool)).ex fun x => (sensitivity g x : ℝ)^(2*k)) ≤
      2*(C (2*k))^(2*k) * (L g:ℝ)^k := by
  let n := 2*k
  have bound (f : BoolFn ι) (x : ι → Bool) : (sensitivity f x : ℝ)^n ≤ (L f : ℝ)^n :=
    pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr (sensitivity_le_card_relevant _ _)).trans
      (card_relevant_le_L f)) n
  rcases (L g).eq_zero_or_pos with e|e
  · apply Law.ex_le_const; intro x
    simpa [e,n,zero_pow hk.ne',zero_pow (show 2*k ≠ 0 by omega)] using bound g x
  have hone : (1:ℝ) ≤ L g := by exact_mod_cast e
  have hc := C_pos n
  let q := √((C n)⁻¹^2 / (L g:ℝ))
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr
    ((pow_le_one₀ (by positivity) ((inv_le_one₀ hc).mpr (C_one n))).trans hone))
  have sqr : q^2 = (C n)⁻¹^2/(L g:ℝ) := Real.sq_sqrt (by positivity)
  let N := fun (J : Finset ι) (x : ι → Bool) => (#{i ∈ J | g (flipAt i x) ≠ g x} : ℝ)
  have mean (x) : (randomSubset ι q).ex (fun J => N J x) = q * sensitivity g x := by
    have h := (randomSubset ι q).ex_card_filter {i | g (flipAt i x) ≠ g x} (· ∈ ·)
    simp only [pr_randomSubset_mem hq.le hq1,sum_const,nsmul_eq_mul',filter_mem_eq_inter,
      filter_inter,univ_inter] at h
    exact h
  have shrink : ((unif (ι → Bool)).ex fun x => (q * sensitivity g x)^n) ≤ 2 := by
    calc _ ≤ (unif (ι → Bool)).ex fun x => (randomSubset ι q).ex fun J => (N J x)^n := by
            apply Law.ex_mono; intro x
            rw [← mean]
            exact Law.jensen_pow _ (fun _ _ => Nat.cast_nonneg _) _
      _ = (ℛ ι q).ex fun ρ => (unif (ι → Bool)).ex fun x => (sensitivity (g ↾ ρ) x : ℝ)^n := by
            rw [Law.ex_comm,← ex_free_fill (fun J x => (N J x)^n)]
            simp only [sensitivity_restrict,N]
      _ ≤ (ℛ ι q).ex fun ρ => (L (g ↾ ρ) : ℝ)^n := Law.ex_mono _ fun ρ => Law.ex_le_const _ (bound _)
      _ ≤ 2 := small_moment hq.le hq1 (r := n) (by rw [sqr,div_mul_cancel₀ _ (by positivity)]) (by omega)
  simp only [mul_pow,Law.ex_const_mul] at shrink
  apply le_of_mul_le_mul_left _ (pow_pos hq n)
  apply shrink.trans_eq
  change 2 = q^(2*k)*(2*C n^(2*k)*(L g:ℝ)^k)
  rw [pow_mul,sqr,pow_mul,div_pow,inv_pow,inv_pow]
  field_simp

end
end Strong
