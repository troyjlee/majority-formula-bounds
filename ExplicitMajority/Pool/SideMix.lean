import ExplicitMajority.Pool.SideWires
import ExplicitMajority.Pool.Pooled

/-!
# One mixing guarantee for every physical side level

The fine-column estimate uses only the number of rows in a lane,
so it works beyond the horizon used for grouping into the center.
-/

namespace ExplicitMajority.Pool

open Side Global.Scale Finset

variable {α : Type} {l r i j : ℕ}

theorem variation_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (y : Fin n → ℕ) (a : ℕ) :
    variation (fun k => y (e k)) a = variation y a := by
  have h : m = n := by simpa using Fintype.card_congr e
  subst n
  exact Equiv.sum_comp e (fun k => ((y k:ℝ) - (a:ℝ)/m)^2)

theorem fine_loss (hl : 4096 ≤ l) (j : ℕ) :
    (T l:ℝ)^j * (144 * (((3*l:ℕ):ℝ)+1)^5 + 1) ≤ (T l:ℝ)^(j+10) := by
  refine le_trans ?_ (mixer_cost hl j)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : (1:ℝ) ≤ 6*(l:ℝ)+1 := by simp
  have hs : (((3*l:ℕ):ℝ)+1)^5 ≤ (6*(l:ℝ)+1)^7 := by
    refine le_trans ?_ (pow_le_pow_right₀ hh (by decide : 5 ≤ 7))
    push_cast
    gcongr
    norm_num
  linarith [one_le_pow₀ (n := 7) hh]

variable (G : Graphs) (L : Layer α (width l r i))

theorem level_mix {pad : α} {mark : α → Bool} (hp : mark pad = false)
    (ho : L.Sorted mark) (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G)
    (hq : L.types ≤ T l^j) (ht : ∀ b, (L.shape b).lists ≤ width l r i)
    (hf : fineHeight (L.batch mark).data (2^laneBits l i) ≤ Ps l) :
    variation (fun k => weight (sideArray G L pad mark k)) (L.cost (unitMark mark)) ≤
      ((T l^(j+10):ℕ):ℝ) * L.cost (unitMark mark) := by
  let X := (L.batch mark).data
  have hz := Inputs.width_pos (l := l) hr i
  have hb (b) : (X b).shape.rows ≤ 2^(laneBits l i + 3*l) := by
    apply (fine_rows X (Nat.two_pow_pos _) hf b).trans
    rw [pow_add, mul_comm]
    have h := (sizes hl).2.2.2.2
    rw [← pow_mul, mul_comm l] at h
    exact Nat.mul_le_mul_left _ h
  have h := fine_all X (G _) (G _) hz (hg _ hz) (η := laneBits l i) (s := 3*l) hb
  have ht' : ∀ b, (X b).shape.lists ≤ width l r i := ht
  rw [charge_of_fit X ht' hz, Fintype.card_fin] at h
  simp only [side_count G L hp ho hr ht hf]
  rw [variation_reindex, ← L.marks_eq, Nat.cast_pow]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (fine_loss hl j)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (L.types:ℝ) ≤ _
  exact_mod_cast hq

end ExplicitMajority.Pool
