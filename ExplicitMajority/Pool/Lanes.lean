import ExplicitMajority.Pool.Estimate

/-!
# From intermediate columns to fine lanes

For prefix lengths a, the number in a fixed lane e lies between
q = ∑ ⌊a j / H⌋ and q + z. Centering each lane about q / z costs
at most its own mass in squared deviation. This absorbs the rounding
even for sparse levels.
-/

namespace ExplicitMajority.Pool

open Finset Routing Mixer

variable {z H η s : ℕ}

def fine (π : ℕ → Equiv.Perm (Fin z)) (H : ℕ) (a : Fin z → ℕ) (k : Fin (z*H)) :=
  let p := finProdFinEquiv.symm k
  laneCount π (fun _ => 0) a H p.2.val p.1

theorem sum_lanes (π : ℕ → Equiv.Perm (Fin z)) (hH : 0 < H)
    (a : Fin z → ℕ) (k : Fin z) :
    (∑ e : Fin H, fine π H a (finProdFinEquiv (k,e))) = mixCount π (fun _ => 0) a k := by
  simp only [fine, Equiv.symm_apply_apply, laneCount, mixCount]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let b : ℕ → Fin H := fun i => ⟨i%H, Nat.mod_lt _ hH⟩
  rw [card_eq_sum_card_fiberwise (f := b) (fun i _ => mem_univ (b i))]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  ext i
  simp only [mem_filter, b, Fin.ext_iff]
  tauto

theorem sum_fine (π : ℕ → Equiv.Perm (Fin z)) (hH : 0 < H) (a : Fin z → ℕ) :
    ∑ k, fine π H a k = ∑ j, a j := by
  rw [← finProdFinEquiv.sum_comp (fine π H a), Fintype.sum_prod_type]
  simp only [sum_lanes π hH, sum_mixCount]

/-- Evaluate the actual fine lane by reading rows t H + e in the intermediate
column, with correct constants after the last row. -/
theorem fine_eval (π : ℕ → Equiv.Perm (Fin z)) (a : Fin z → ℕ)
    {h p : ℕ} (hp : h ≤ p*H) (ha : ∀ j, a j ≤ h)
    (k : Fin z) (e : Fin H) :
    weight (fun t : Fin p => decide (t.val*H+e.val < a ((π (t.val*H+e.val)).symm k))) =
      fine π H a (finProdFinEquiv (k,e)) := by
  have hH : 0 < H := Nat.zero_lt_of_lt e.isLt
  have he (j : Fin z) :
      ((Ico 0 (0+a j)).filter fun i => i%H = e.val ∧ π i j = k).card =
      ∑ t : Fin p, if t.val*H+e.val < a j then (if π (t.val*H+e.val) j = k then 1 else 0)
        else 0 := by
    let g : Fin p ↪ ℕ := ⟨fun t => t.val*H+e.val, fun t u hu =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right hH (Nat.add_right_cancel hu))⟩
    have heq : (Ico 0 (0+a j)).filter (fun i => i%H = e.val ∧ π i j = k) =
        (univ.filter fun t => g t < a j ∧ π (g t) j = k).map g := by
      ext i
      simp only [mem_filter, mem_map, mem_univ, true_and, mem_Ico, Nat.zero_le, zero_add]
      constructor
      · rintro ⟨hi,hi',hk⟩
        have hg : i/H < p := (Nat.div_lt_iff_lt_mul hH).mpr (hi.trans_le ((ha j).trans hp))
        have hg' : g ⟨i/H,hg⟩ = i := by
          change i/H*H+e.val = i
          rw [← hi', Nat.div_add_mod']
        exact ⟨_,by rw [hg']; exact ⟨hi,hk⟩,hg'⟩
      · rintro ⟨t,⟨ht,hk⟩,rfl⟩
        refine ⟨ht,?_,hk⟩
        change (t.val*H+e.val)%H = e.val
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e.isLt]
    rw [heq, card_map, card_filter]
    exact sum_congr rfl fun t _ => by
      change (if g t < a j ∧ π (g t) j = k then 1 else 0) =
        (if g t < a j then (if π (g t) j = k then 1 else 0) else 0)
      by_cases ht : g t < a j <;> simp [ht]
  simp only [fine, Equiv.symm_apply_apply, laneCount, he, weight, card_filter,
    decide_eq_true_eq]
  rw [sum_comm (s := (univ : Finset (Fin z)))]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single ((π (t.val*H+e.val)).symm k)]
  · simp
  · intro j _ hj
    simp [show π (t.val*H+e.val) j ≠ k from mt (Equiv.eq_symm_apply _).mpr hj]
  · simp

def laneMass (H : ℕ) (a : Fin z → ℕ) (e : Fin H) :=
  ∑ j, laneLen H e.val 0 (a j)

theorem lane_bounds (a : Fin z → ℕ) (e : Fin H) :
    (∑ j, a j/H) ≤ laneMass H a e ∧ laneMass H a e ≤ (∑ j, a j/H) + z := by
  have hH : 0 < H := Nat.zero_lt_of_lt e.isLt
  have hb (j : Fin z) :
      a j/H ≤ laneLen H e.val 0 (a j) ∧ laneLen H e.val 0 (a j) ≤ a j/H + 1 := by
    have h0 : cdiv 0 H = 0 := Nat.eq_zero_of_le_zero ((cdiv_le_iff hH).mpr (by simp))
    simp only [laneLen, zero_add, Nat.zero_sub, h0, Nat.sub_zero]
    constructor
    · by_contra! hx
      have hd := Nat.mul_le_mul_right H hx
      rw [Nat.succ_mul] at hd
      have := hd.trans (Nat.div_mul_le_self (a j) H)
      have := (cdiv_le_iff hH).mp (le_refl (cdiv (a j-e.val) H))
      omega
    · rw [cdiv_le_iff hH, Nat.succ_mul]
      have := Nat.div_add_mod' (a j) H
      have := Nat.mod_lt (a j) hH
      omega
  refine ⟨sum_le_sum fun j _ => (hb j).1, ?_⟩
  simpa [laneMass, sum_add_distrib] using sum_le_sum (s := univ) fun j _ => (hb j).2

end ExplicitMajority.Pool
