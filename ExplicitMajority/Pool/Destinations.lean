import ExplicitMajority.Pool.SideMix
import ExplicitMajority.Pool.Reference

/-!
# Copied budgets for each destination of a side level

Groups are contiguous and fixed before evaluation. Their width is
S_i/S_(i−depth), with the index difference truncated at zero.
-/

namespace ExplicitMajority.Pool

open Side Global.Scale Filter Finset Routing SlotTree

variable {α : Type} {l r i j : ℕ}

def bottom (l i : ℕ) := i - depth l

def groupSize (l i : ℕ) := 2^(widthBits l i - widthBits l (bottom l i))

theorem groupSize_pos (l i : ℕ) : 0 < groupSize l i := Nat.two_pow_pos _

theorem groupSize_mul (l i : ℕ) : S l (bottom l i) * groupSize l i = S l i := by
  have hh := width_mono l (show bottom l i ≤ i from Nat.sub_le _ _)
  unfold S at hh
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hh
  rw [groupSize, S, S, ← pow_add, Nat.add_sub_of_le hh]

def partitionCols (l r i : ℕ) :
    Fin (r*S l (bottom l i)) × Fin (groupSize l i) ≃ Fin (r*S l i) :=
  finProdFinEquiv.trans (finCongr (by rw [mul_assoc, groupSize_mul]))

theorem first_cut (hl : 4096 ≤ l) (i : ℕ) :
    groupSize l i * cut l i (bottom l i) = K l := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < S l (bottom l i) from Nat.two_pow_pos _)
  rw [mul_right_comm, mul_comm (groupSize _ _), groupSize_mul, mul_comm (S _ _)]
  exact cut_eq hl (by unfold bottom; omega)

theorem first_root (hl : 4096 ≤ l) (i : ℕ) :
    let z := cut l i (bottom l i)
    let G := capGroup (groupSize_pos l i) (show 0 < Ps l from Nat.two_pow_pos _)
    (capPass (K l) (reference z) G).count true = K l ∧
    ∀ e ∈ capEmits (K l) (reference z) G, e.count true = 0 :=
  root_only _ _ ((cut_le l (Nat.sub_le _ _)).trans (cap_fits hl))
    (Nat.two_pow_pos _) (first_cut hl i)

def remaining (l r i k : ℕ) (x : Fin (r*S l i) → Fin (Ps l) → Bool) :=
  pastAll (partitionCols l r i) (groupSize_pos l i) (show 0 < Ps l from Nat.two_pow_pos _)
    (K l) (cut l i k) x

theorem remaining_le (hl : 4096 ≤ l) {k : ℕ} (hk : k ≤ i)
    (x : Fin (r*S l i) → Fin (Ps l) → Bool) :
    remaining l r i k x ≤ overflow (fun j => weight (x j)) (cut l i k) :=
  pastAll_le _ _ _ ((cut_le l hk).trans (cap_fits hl)) (Nat.two_pow_pos _) (cut_le l hk) x

/-- The unrestricted first piece is charged to all input marks. Subsequent
pieces are charged to all marks past the preceding reference position. -/
structure Destinations (l r i a m : ℕ) (x : Fin (r*S l i) → Fin (Ps l) → Bool) : Prop where
  unrestricted : depth l < i → paid l r a (bottom l i) m
  next : ∀ k, bottom l i ≤ k → k < i → paid l r a (k+1) (remaining l r i k x)
  remainder : paid l r a (i+block l) (remaining l r i i x)

theorem destinations (a j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {α : Type} {r i : ℕ},
    0 < r → ∀ (G : Graphs), Good G → ∀ (L : Layer α (width l r i)) (pad : α)
    (mark : α → Bool), mark pad = false → L.Sorted mark → L.types ≤ T l^j →
    (∀ b, (L.shape b).lists ≤ width l r i) →
    fineHeight (L.batch mark).data (2^laneBits l i) ≤ Ps l →
    L.cost (unitMark mark) * (U l * H l^i) ≤ r*A l →
    Destinations l r i a (L.cost (unitMark mark)) (sideArray G L pad mark) := by
  filter_upwards [eventually_ge_atTop (4096^2), H_reserve (a+(j+10)), H_reserve a]
    with l hl ht ht'
  intro α r i hr G hg L pad mark hp ho hq hb hf hm
  have hl' : 4096 ≤ l := by omega
  rw [pow_add] at ht
  have hv := level_mix G L hp ho hl' hr hg hq hb hf
  constructor
  · intro hi
    exact paid_inward hl' ht' hi.le hm
  · intro k hk hki
    unfold bottom at hk
    exact paid_mono (paid_successive hl hr ht (by omega : i ≤ k + depth l) hm hv)
      (remaining_le hl' hki.le _)
  · apply paid_mono (paid_outward hl hr ht hm hv)
    simpa only [cut_last] using remaining_le (i := i) (r := r) hl' le_rfl (sideArray G L pad mark)

/-- The exterior of the center goes to level j₀. -/
theorem center_destination (a j : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ {r t : ℕ},
    0 < r → ∀ (G : Graphs), Good G → ∀ (P : Inputs l r t) (b : Bool)
    (y : Fin (Round.size l r t) → Bool), P.Valid (T l^j) b y →
    paid l r a (first l) (overflow (P.centerCounts G) (K l)) := by
  filter_upwards [eventually_ge_atTop (4096^2), H_reserve (a+(j+10))] with l hl ht
  intro r t hr G hg P b y hp
  rw [pow_add] at ht
  apply paid_exterior hl hr ht (m := ∑ k, P.centerCounts G k)
  · rw [Inputs.centerCounts, count_sum]
    exact (marks_le _).trans hp.budget
  · rw [Nat.cast_pow]
    exact P.center_variance G (by omega) hr hg hp

end ExplicitMajority.Pool
