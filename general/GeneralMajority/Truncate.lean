import GeneralMajority.Scale
import Majority.ParityShrinkage.Waste

/-! # Truncating the cost of a segment or a member -/

namespace Strong
open Majority Complexity
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {p b z : ℝ} {m : ℕ}

/-- Cost of one of the two constant defaults on an exceptional event. -/
def segmentCost (m : ℕ) := (2*M (r m))^(r m)
theorem segmentCost_pos (m : ℕ) : 0 < segmentCost m := by
  have := M_one (r m); unfold segmentCost; positivity

def tailCost (m : ℕ) := 2*C (r m)^2 + M (r m)^r m
theorem tailCost_pos (m : ℕ) : 0 < tailCost m := by
  have := M_one (r m); have := C_pos (r m); unfold tailCost; positivity

theorem truncate_le {x t : ℝ} {n : ℕ} (hn : 0 < n) (ht : 0 < t) (hx : 0 ≤ x) :
    x ≤ t + x^n/t^(n-1) := by
  rcases le_total x t with h|h
  · exact le_add_of_le_of_nonneg h (by positivity)
  · refine le_add_of_nonneg_of_le ht.le ((le_div_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h (n-1)) hx).trans_eq
      (by rw [← pow_succ',Nat.sub_add_cancel hn])

namespace Scale
variable (P : Scale m)

def cap := P.W / P.q

theorem cap_pos : 0 < P.cap := div_pos P.W_pos P.pos
theorem cap_eq : P.cap * P.γ = P.η := by
  rw [cap,div_mul_eq_mul_div,mul_comm _ P.γ,P.γW,mul_div_cancel_right₀ _ P.pos.ne']

def excess (x : ℝ) := x^r m/P.cap^(r m-1)

theorem expected_excess (hp : 0 < p) (hp' : p ≤ P.γ) {g : BoolFn ι}
    (size : p^2 * L g ≤ 2*P.W) :
    ((ℛ ι p).ex fun ρ => P.excess (L (g ↾ ρ))) ≤ segmentCost m * (P.η * P.W) := by
  have hq := P.pos
  have hW := P.W_pos
  have hM := M_one (r m)
  have hc := P.cap_pos
  have hr := r_pos m
  unfold excess
  rw [Law.ex_div_const]
  apply (div_le_div_of_nonneg_right (moment hp (hp'.trans P.γ_one) hr.ne'
    (by linarith [P.W_one]) size) (by positivity)).trans
  calc
    _ = segmentCost m * (P.q^(r m-1)*P.W) := by
      rw [cap,segmentCost,div_pow,div_div_eq_mul_div,
        show M (r m)*(2*P.W) = 2*M (r m)*P.W by ring,mul_pow _ P.W]
      have e : P.W ^ r m = P.W^(r m-1)*P.W := by rw [← pow_succ,Nat.sub_add_cancel hr]
      rw [e]; field_simp
    _ ≤ _ := by have := segmentCost_pos m; gcongr; exact P.r_budget

theorem tail (hp : 0 < p) (hp1 : p ≤ 1) {g : BoolFn ι}
    (small : (P.η*p)^2 * L g ≤ 1) :
    ((ℛ ι p).ex fun ρ => Φover P.θ (g ↾ ρ)) ≤ tailCost m * P.η * (p^2 * L g) := by
  let n := r m
  let z := p^2*(L g:ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have hr : 0 < n := r_pos m
  have ht := P.θ_pos
  have he := P.η_pos
  have hq := P.pos
  have hc := C_pos n
  have hm := M_one n
  have ratio : z/P.θ ≤ P.q := by
    rw [θ,div_div_eq_mul_div,div_one]
    unfold z
    rw [mul_pow] at small
    linarith only [mul_le_mul_of_nonneg_right small hq.le]
  have lower : 1/P.θ ≤ P.q := by
    rw [θ,one_div_one_div]
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ he.le P.η_le)
  have hover (f : BoolFn ι) : Φover P.θ f ≤
      (if 2 ≤ L f then (L f:ℝ)^n else 0) / P.θ^(n-1) := by
    by_cases h : P.θ < Φ f
    · have ub := h.trans_le (Φ_le_L f)
      have two : 2 ≤ L f := Nat.succ_le_of_lt (by exact_mod_cast P.θ_one.trans_lt ub)
      rw [Φover,if_pos h,if_pos two,le_div_iff₀ (by positivity)]
      apply (mul_le_mul (Φ_le_L f) (pow_le_pow_left₀ ht.le ub.le (n-1)) (by positivity)
        (Nat.cast_nonneg _)).trans_eq
      rw [← pow_succ',Nat.sub_add_cancel hr]
    · rw [Φover,if_neg h]; split_ifs <;> positivity
  refine (Law.ex_mono _ fun ρ => hover (g ↾ ρ)).trans ?_
  rw [Law.ex_div_const]
  have hcost : 2*C n^2 ≤ tailCost m ∧ M n^n ≤ tailCost m :=
    ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩
  rcases le_total z ((C n)⁻¹^2) with s|s
  · apply (div_le_div_of_nonneg_right (small_tail hp hp1 (r := n) s) (by positivity)).trans
    have h1 : (1/P.θ)^(n-1) ≤ P.η :=
      (pow_le_pow_left₀ (by positivity) lower _).trans P.r_budget
    calc _ = 2*C n^2 * (1/P.θ)^(n-1)*z := by rw [div_pow,one_pow]; unfold z; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hcost.1 h1 (by positivity)
        (tailCost_pos m).le) hz
  · have bound := large_moment hp hp1 hr.ne' (g := g) s
    refine (div_le_div_of_nonneg_right ((Law.ex_mono _ fun ρ => ?_).trans bound) (by positivity)).trans ?_
    · split_ifs <;> first | exact le_rfl | positivity
    have h1 : (z/P.θ)^(n-1) ≤ P.η :=
      (pow_le_pow_left₀ (by positivity) ratio _).trans P.r_budget
    calc _ = M n^n * (z/P.θ)^(n-1)*z := by
            change (M n * z)^n / _ = _
            rw [div_pow,mul_pow,show z^n = z^(n-1)*z by rw [← pow_succ,Nat.sub_add_cancel hr]]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hcost.2 h1 (by positivity)
        (tailCost_pos m).le) hz

end Scale
end
end Strong
