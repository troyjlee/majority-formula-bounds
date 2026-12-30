import ExplicitMajority.Central.Third
import ExplicitMajority.Central.Corner

/-!
# Paying for the first rejoining pass from the signed first moment
-/

namespace ExplicitMajority.Central

open Finset Pool Routing Global Global.Scale Schedule.Exact

variable {l r i q : ℕ}

theorem rounded (x : ℝ) : |(⌊x⌋:ℝ) - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem reference (d : Passes) (i w : ℕ) :
    ∃ a f : ℤ, ∑ k, (bandDev 0 w (d.A i k) (d.F i k) a f:ℝ) ≤ 6 * d.dev i := by
  exact ⟨_,_,d.special_dev_le i 0 w _ _ (rounded _) (rounded _)⟩

theorem gap_constant (hl : 4096 ≤ l) (hq : 1 ≤ q) (r i C : ℕ) (hc : C ≤ 4096) :
    (C:ℝ)*r ≤ gap q l r i := by
  have ht : (C:ℝ) ≤ T l := by
    exact_mod_cast (show C ≤ T l by have := base_le l; omega)
  have ht' : (1:ℝ) ≤ T l := by
    exact_mod_cast (show 1 ≤ T l by have := two_le_T l; omega)
  have hp : (C:ℝ) ≤ (T l:ℝ)^(q*m l) := ht.trans
    (le_self_pow₀ ht' (Nat.mul_pos hq (by have := m_ge l; omega)).ne')
  have hs : (1:ℝ) ≤ dyadic l (shrinkExp i) := by exact_mod_cast dyadic_pos _ _
  rw [mul_comm, gap]
  exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg r)).trans
    (le_mul_of_one_le_right (by positivity) hs)

theorem gap_nine (hl : 4096 ≤ l) (hq : 1 ≤ q) (r i : ℕ) : 9*r ≤ gap q l r i := by
  simpa using gap_constant hl hq r i 9 (by decide)

theorem depth_le (l : ℕ) : l+root l+1 ≤ 7*T l := by
  have := (root_le l).trans (Nat.succ_le_succ (Nat.sqrt_le_self l))
  have := base_le l
  omega

theorem six_le (hl : 4096 ≤ l) {a b x y u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hx : x ≤ a) (hy : y ≤ 6*b) :
    x + y ≤ (T l:ℝ)^2 * (a + b + u) := by
  have ht : (6:ℝ) ≤ (T l:ℝ)^2 := by
    have h : (3:ℝ) ≤ T l := by exact_mod_cast (show 3 ≤ T l by have := base_le l; omega)
    nlinarith
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ a+b+u)]

theorem main_le (K : ℕ) (R : Routes l r) (x y : Fin r → ℕ) (h : Bool) (i : ℕ) :
    ∑ k, ((run K R x y i).main h k:ℝ) ≤ (trace K R x y).mass i := by
  simp only [Passes.mass, trace, layout, sum_add_distrib]
  cases h
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

theorem third_fits (K : ℕ) (G : Graphs) (R : Routes l r) (x y : Fin r → ℕ)
    (h : Bool) (hl : 4096 ≤ l) (hq : 1 ≤ q) :
    let d := trace K (early G R) x y
    ∃ B : Fin (lanes l 3) → Bands r, Fits (G r) l ((run K (early G R) x y 3).main h)
      (scale l r 3) (d.mass 3 + d.dev 2) (gap q l r 3) B := by
  intro d
  have hd : 0 ≤ d.dev 2 := sum_nonneg fun _ _ => by positivity
  have hu : 0 ≤ scale l r 3 :=
    mul_nonneg ((Nat.cast_nonneg _).trans (r_le_E l r)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨a,f,hc⟩ := reference d 2 (mainCut l 2)
  obtain ⟨ha,hf⟩ := second_close K G (front G R) x y
  have hm := main_le K (early G R) x y h 3
  have hy := third_main K G R x y h
  dsimp only at hy
  rw [hy] at hm ⊢
  exact ⟨_, rejoin_fits (G r) (depth_le l) (second_cut l) _ _ a f _ (strip_le K l x y h) h ha hf
    (gap_nine hl hq r 3) hu (six_le hl (d.mass_nonneg 3) hd hu hm hc)⟩

end ExplicitMajority.Central
