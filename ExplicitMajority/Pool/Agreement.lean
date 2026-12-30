import ExplicitMajority.Pool.Destinations

/-!
# Agreement of the two views of a nearby side level

The cap tree sees the same group count as the center. The proof tracks
each physical index through both nestings of the product of finite sets.
-/

namespace ExplicitMajority.Pool

open Side Routing SlotTree Finset

variable {l r i : ℕ} {α : Type}

theorem near_base (hi : i ≤ depth l) : r*S l (bottom l i) = r := by
  simp [bottom, Nat.sub_eq_zero_of_le hi, S, widthBits]

theorem near_width (hi : i ≤ depth l) :
    mult l i * 2^laneBits l i = groupSize l i := by
  have hh := width_mul l 1 i
  simpa [width, S, groupSize, bottom, Nat.sub_eq_zero_of_le hi, widthBits] using hh

def offset (hi : i ≤ depth l) :
    Fin (mult l i) × Fin (2^laneBits l i) ≃ Fin (groupSize l i) :=
  finProdFinEquiv.trans (finCongr (near_width hi))

theorem near_index (hi : i ≤ depth l) (k : Fin r) (a : Fin (mult l i))
    (b : Fin (2^laneBits l i)) :
    partitionCols l r i (finCongr (near_base hi).symm k, offset hi (a,b)) =
      sideIndex l r i (finProdFinEquiv (finProdFinEquiv (k,a),b)) := by
  apply Fin.ext
  change b.val + 2^laneBits l i * a.val + groupSize l i * k.val =
    b.val + 2^laneBits l i * (a.val + mult l i * k.val)
  rw [← near_width hi]
  ring

def rawNear (hi : i ≤ depth l) (x : Fin (r*S l i) → Fin (Ps l) → Bool) (k : Fin r)
    (v : Fin (groupSize l i) × Fin (Ps l)) :=
  x (partitionCols l r i (finCongr (near_base hi).symm k,v.1)) v.2

theorem near_count (G : Graphs) (L : Layer α (width l r i))
    {pad : α} {mark : α → Bool} (hp : mark pad = false) (ho : L.Sorted mark)
    (hr : 0 < r) (hi : i ≤ depth l) (ht : ∀ b, (L.shape b).lists ≤ width l r i)
    (hf : fineHeight (L.batch mark).data (2^laneBits l i) ≤ Ps l) (k : Fin r) :
    (capGroup (groupSize_pos l i) (show 0 < Ps l from Nat.two_pow_pos _)).raw
      (rawNear hi (sideArray G L pad mark) k) =
      group finProdFinEquiv (count (L.batch mark).data (sidePerm G l r i)) k := by
  rw [raw_group, ← (offset hi).sum_comp, Fintype.sum_prod_type, group]
  apply sum_congr rfl
  intro a _
  refine Eq.trans ?_ (recover (L.batch mark).data (sidePerm G l r i)
    (Nat.two_pow_pos (laneBits l i)) (finProdFinEquiv (k,a)))
  apply sum_congr rfl
  intro b _
  dsimp only [rawNear]
  erw [near_index hi k a b, side_count G L hp ho hr ht hf, Equiv.symm_apply_apply]

theorem near_root (G : Graphs) (L : Layer α (width l r i))
    {pad : α} {mark : α → Bool} (hp : mark pad = false) (ho : L.Sorted mark)
    (hr : 0 < r) (hi : i ≤ depth l) (ht : ∀ b, (L.shape b).lists ≤ width l r i)
    (hf : fineHeight (L.batch mark).data (2^laneBits l i) ≤ Ps l) (k : Fin r) :
    (capPass (K l) (rawNear hi (sideArray G L pad mark) k)
      (capGroup (groupSize_pos l i) (show 0 < Ps l from Nat.two_pow_pos _))).count true =
      min (group finProdFinEquiv (count (L.batch mark).data (sidePerm G l r i)) k) (K l) := by
  rw [count_capPass (show 1 ≤ K l from Nat.two_pow_pos _), near_count G L hp ho hr hi ht hf]

end ExplicitMajority.Pool
