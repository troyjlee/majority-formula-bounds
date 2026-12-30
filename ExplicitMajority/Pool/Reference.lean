import ExplicitMajority.Pool.Overflow

/-!
# The reference profiles on balanced cap trees

The group tree has one subtree per fine column. A reference assignment
marks the first z slots in each column. All cut positions are determined
by that assignment alone.
-/

namespace ExplicitMajority.Pool

open Routing SlotTree Finset Side

variable {n f p w z : ℕ}

def treeColumn (hp : 0 < p) (k : Fin f) : SlotTree (Fin f × Fin p) :=
  ofList ((List.finRange p).map (fun t => (k,t)))
    (List.ne_nil_of_length_pos (by simpa using hp))

theorem raw_column (hp : 0 < p) (k : Fin f) (x : Fin f × Fin p → Bool) :
    (treeColumn hp k).raw x = weight (fun t => x (k,t)) := by
  rw [← raw_balancedTree _ hp, treeColumn, raw, raw, slots_ofList, slots_balancedTree,
    List.map_map]
  rfl

def reference (z : ℕ) (i : Fin f × Fin p) := decide (i.2.val < z)

theorem raw_reference (hp : 0 < p) (k : Fin f) (hz : z ≤ p) :
    (treeColumn hp k).raw (reference z) = z := by
  rw [raw_column, weight, card_filter]
  simpa [reference] using Init.count_band 0 z p hz

def capGroup (hf : 0 < f) (hp : 0 < p) :=
  bindTree (treeColumn hp) (balancedTree f hf)

theorem raw_group (hf : 0 < f) (hp : 0 < p) (x : Fin f × Fin p → Bool) :
    (capGroup hf hp).raw x = ∑ k, weight (fun t => x (k,t)) := by
  rw [capGroup, raw_bindTree, sum_slots_balancedTree]
  simp only [raw_column]

theorem raw_group_ref (hf : 0 < f) (hp : 0 < p) (hz : z ≤ p) :
    (capGroup hf hp).raw (reference z) = f*z := by
  rw [capGroup, raw_bindTree, sum_slots_balancedTree]
  simp [raw_reference hp _ hz]

/-- At the first cutoff the reference designates all K ranks at the
group root and no rank at any emitted list. -/
theorem root_only {K : ℕ} (hf : 0 < f) (hp : 0 < p) (hz : z ≤ p) (hK : 0 < K)
    (he : f*z = K) :
    (capPass K (reference z) (capGroup hf hp)).count true = K ∧
    ∀ e ∈ capEmits K (reference z) (capGroup hf hp), e.count true = 0 := by
  have hh := (raw_group_ref hf hp hz).trans he
  exact ⟨by rw [count_capPass hK, hh, min_self],
    count_capEmits_eq_zero hK _ _ hh.le⟩

def past (hf : 0 < f) (hp : 0 < p) (K z : ℕ) (x : Fin f × Fin p → Bool) :=
  let G := capGroup hf hp
  let y := reference (f := f) (p := p) z
  ((capPass K x G).count true - (capPass K y G).count true) +
    (List.zipWith (fun e e' => e.count true - e'.count true)
      (capEmits K x G) (capEmits K y G)).sum

theorem past_le {K : ℕ} (hf : 0 < f) (hp : 0 < p) (hz : z ≤ p) (hK : 0 < K)
    (hk : z ≤ K) (x : Fin f × Fin p → Bool) :
    past hf hp K z x ≤ ∑ k, (weight (fun t => x (k,t)) - z) := by
  have h := transfer_excess hK (treeColumn hp) x (reference z) (balancedTree f hf)
    (fun k _ => (raw_reference hp k hz).le.trans hk)
  rw [sum_slots_balancedTree] at h
  simp only [raw_reference hp _ hz, raw_column] at h
  exact h

/-- Sum over any predetermined partition into equally sized groups. -/
def pastAll (e : Fin w × Fin f ≃ Fin n) (hf : 0 < f) (hp : 0 < p) (K z : ℕ)
    (x : Fin n → Fin p → Bool) :=
  ∑ j, past hf hp K z (fun u => x (e (j,u.1)) u.2)

theorem pastAll_le {K : ℕ} (e : Fin w × Fin f ≃ Fin n) (hf : 0 < f) (hp : 0 < p)
    (hz : z ≤ p) (hK : 0 < K) (hk : z ≤ K) (x : Fin n → Fin p → Bool) :
    pastAll e hf hp K z x ≤ overflow (fun k => weight (x k)) z := by
  rw [overflow, ← e.sum_comp (fun k => weight (x k) - z), Fintype.sum_prod_type]
  exact sum_le_sum fun j _ => past_le hf hp hz hK hk (fun u => x (e (j,u.1)) u.2)

end ExplicitMajority.Pool
