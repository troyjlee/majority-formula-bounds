import ExplicitMajority.Pool.Groups

/-!
# Actual side slots and the cost of padding

Each type on a side level fits one band. The unfilled last lane block
can be padded in place, reserving one slot per fine column for that type.
-/

namespace ExplicitMajority.Pool

open Finset Routing

namespace Shape

variable {z H : ℕ} {α M : Type} [AddCommMonoid M] (S : Shape z)

def laneRows (H : ℕ) := cdiv S.rows H

theorem laneRows_ge (hH : 0 < H) : S.rows ≤ S.laneRows H * H :=
  (cdiv_le_iff hH).mp le_rfl

theorem lane_capacity (hH : 0 < H) (hg : S.g = 1) :
    S.laneRows H * (z*H) ≤ S.lists*S.h + z*H := by
  have ht : S.laneRows H * H < S.rows + H := (Side.up_bounds _ hH).2
  have he : S.laneRows H * H * S.d ≤ S.h + H * S.d := by
    have hl := Nat.mul_le_mul_right S.d (show S.laneRows H * H + 1 ≤ S.rows + H from ht)
    rw [add_mul, add_mul, one_mul] at hl
    have := S.rows_lt
    omega
  rw [lists, hg, one_mul, ← congrArg (fun n => n*H) S.width]
  calc
    _ = S.k * (S.laneRows H * H * S.d) := by ring
    _ ≤ S.k * (S.h + H * S.d) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

def lane (π : ℕ → Equiv.Perm (Fin z)) (pad : α) (x : Fin S.k → Fin S.h → α)
    (k : Fin z) (e : Fin H) (t : Fin (S.laneRows H)) :=
  if hi : t.val*H + e.val < S.rows then S.shuffle π pad x k ⟨_,hi⟩ else pad

theorem lane_eval (π : ℕ → Equiv.Perm (Fin z)) {pad : α} {mark : α → Bool}
    (hp : mark pad = false) {x : Fin S.k → Fin S.h → α} {a : Fin S.k → ℕ}
    (hx : S.Ordered mark x a) (k : Fin z) (e : Fin H) :
    weight (fun t => mark (S.lane π pad x k e t)) =
      fine π H (S.lengthAt a) (finProdFinEquiv (k,e)) := by
  rw [← fine_eval π _ (S.laneRows_ge (Nat.zero_lt_of_lt e.isLt)) (S.length_le hx.1)]
  congr 1
  funext t
  unfold lane
  split
  · exact S.prefix_at hp hx _ _
  · rename_i hn
    rw [hp, decide_eq_false (not_lt.mpr ((S.length_le hx.1 _).trans (not_lt.mp hn)))]

theorem lane_sum (π : ℕ → Equiv.Perm (Fin z)) (hH : 0 < H)
    (pad : α) (x : Fin S.k → Fin S.h → α) (f : α → M) (hp : f pad = 0) :
    (∑ k, ∑ e : Fin H, ∑ t, f (S.lane π pad x k e t)) = ∑ j, ∑ i, f (x j i) := by
  rw [← S.shuffle_sum π pad x f hp]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  refine Eq.trans ?_ (sum_padded (S.laneRows_ge hH) (fun i => f (S.shuffle π pad x k i)))
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro e _
  unfold lane
  split <;> simp [hp]

end Shape

variable {ι : Type} [Fintype ι] {z H p : ℕ} (X : ι → Profile z)

def fineHeight (H : ℕ) := ∑ i, (X i).shape.laneRows H

theorem single_band (hz : 0 < z) {S : Shape z} (hl : S.lists ≤ z) : S.g = 1 := by
  have hh := S.factor
  rw [max_eq_left hl] at hh
  exact Nat.eq_of_mul_eq_mul_right hz (by rw [hh, one_mul])

theorem fine_capacity (hz : 0 < z) (hH : 0 < H) (ht : ∀ i, (X i).shape.lists ≤ z) :
    fineHeight X H * (z*H) ≤ volume X + Fintype.card ι * (z*H) := by
  rw [fineHeight, sum_mul]
  simpa [volume, sum_add_distrib] using (sum_le_sum (s := univ)
    fun i _ => (X i).shape.lane_capacity hH (single_band hz (ht i)))

theorem fine_fits (hz : 0 < z) (hH : 0 < H) (ht : ∀ i, (X i).shape.lists ≤ z)
    (hp : volume X + Fintype.card ι * (z*H) ≤ p*(z*H)) :
    fineHeight X H ≤ p :=
  Nat.le_of_mul_le_mul_right ((fine_capacity X hz hH ht).trans hp) (Nat.mul_pos hz hH)

theorem fine_rows (hH : 0 < H) (hp : fineHeight X H ≤ p) (i : ι) :
    (X i).shape.rows ≤ p*H := by
  apply ((X i).shape.laneRows_ge hH).trans
  exact Nat.mul_le_mul_right _ ((single_le_sum (f := fun k => (X k).shape.laneRows H)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hp)

end ExplicitMajority.Pool
