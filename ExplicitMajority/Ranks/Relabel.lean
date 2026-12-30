import ExplicitMajority.Threshold
import Mathlib.Data.List.MinMax

/-!
# Relabeling a gate to suit its input costs

Manuscript, §3.1 "Substitution and multipliers" and the end of the proof of Lemma 4. If a gate is
symmetric under permutations of a block of `Q` inputs, its labels may be chosen within the
block. Averaging over the `Q` cyclic relabelings shows that one of them gives the block a
substituted cost at most `(leaves / Q) · S`, where `S` is the total input cost
(`exists_charge_le`).

* `bestRename shifts c f` is the relabeling `f.rename s`, `s ∈ shifts`, of least cost `c`; it is
  computable. It computes the same function when every `s` preserves the function
  (`eval_bestRename`) and costs at most any of the candidates (`charge_bestRename_le`).
* `rotations Q` are the cyclic shifts of `Fin Q`, and `blockRotations Q` shift each of two
  columns separately. `charge_bestRename_rotations` and `charge_bestRename_blockRotations` give
  `Q · cost ≤ S · leaves`.
-/

namespace ExplicitMajority

namespace Formula

variable {α β : Type*}

theorem charge_add_weights {M : Type*} [AddCommMonoid M] (w w' : α → M) (f : Formula α) :
    f.charge (w + w') = f.charge w + f.charge w' := by
  induction f with
  | var i => rfl
  | const b => simp
  | and f g ihf ihg => simp only [charge, ihf, ihg]; abel
  | or f g ihf ihg => simp only [charge, ihf, ihg]; abel

theorem charge_sum_weights {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (w : ι → α → M)
    (f : Formula α) : f.charge (∑ r ∈ s, w r) = ∑ r ∈ s, f.charge (w r) := by
  induction f with
  | var i => simp [Finset.sum_apply]
  | const b => simp
  | and f g ihf ihg => simp only [charge, ihf, ihg, Finset.sum_add_distrib]
  | or f g ihf ihg => simp only [charge, ihf, ihg, Finset.sum_add_distrib]

theorem charge_const_weight (a : ℕ) (f : Formula α) : f.charge (fun _ => a) = a * f.leaves := by
  induction f with
  | var i => simp
  | const b => simp
  | and f g ihf ihg => simp only [charge, leaves, ihf, ihg, mul_add]
  | or f g ihf ihg => simp only [charge, leaves, ihf, ihg, mul_add]

theorem charge_rename {M : Type*} [AddCommMonoid M] (w : β → M) (g : α → β) (f : Formula α) :
    (f.rename g).charge w = f.charge (w ∘ g) := by
  rw [rename, charge_subst]
  rfl

/-- **Averaging.** If the weights `w r`, `r ∈ ι`, charge every variable at most `A` in total, then
some `w r` charges `f` at most `A · leaves f / |ι|`. -/
theorem exists_charge_le {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → α → ℕ) (A : ℕ)
    (hw : ∀ v, ∑ r, w r v ≤ A) (f : Formula α) :
    ∃ r, Fintype.card ι * f.charge (w r) ≤ A * f.leaves := by
  have hsum : ∑ r, f.charge (w r) ≤ A * f.leaves := by
    rw [← charge_sum_weights, ← charge_const_weight]
    exact charge_mono (fun v => by simpa [Finset.sum_apply] using hw v) f
  by_contra h
  have h' : ∀ r, A * f.leaves < Fintype.card ι * f.charge (w r) :=
    fun r => not_le.mp fun hr => h ⟨r, hr⟩
  have hlt : ∑ _r : ι, A * f.leaves < ∑ r, Fintype.card ι * f.charge (w r) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => h' r
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at hlt
  have := Nat.mul_le_mul_left (Fintype.card ι) hsum
  omega

/-- The relabeling `f.rename s`, `s ∈ shifts`, of least cost under `c` (or `f` if there are no
shifts). -/
def bestRename (shifts : List (α → α)) (c : α → ℕ) (f : Formula α) : Formula α :=
  match shifts.argmin fun s => f.charge (c ∘ s) with
  | some s => f.rename s
  | none => f

theorem eval_bestRename {shifts : List (α → α)} (c : α → ℕ) {f : Formula α}
    (h : ∀ s ∈ shifts, ∀ x : α → Bool, f.eval (x ∘ s) = f.eval x) (x : α → Bool) :
    (bestRename shifts c f).eval x = f.eval x := by
  unfold bestRename
  split
  · rename_i s hs
    rw [eval_rename]
    exact h s (List.argmin_mem hs) x
  · rfl

theorem leaves_bestRename (shifts : List (α → α)) (c : α → ℕ) (f : Formula α) :
    (bestRename shifts c f).leaves = f.leaves := by
  unfold bestRename
  split
  · exact leaves_rename _ _
  · rfl

theorem charge_bestRename_le {shifts : List (α → α)} (c : α → ℕ) (f : Formula α) {s : α → α}
    (hs : s ∈ shifts) : (bestRename shifts c f).charge c ≤ f.charge (c ∘ s) := by
  unfold bestRename
  split
  · rename_i s₀ hs₀
    rw [charge_rename]
    exact List.le_of_mem_argmin hs hs₀
  · rename_i hnone
    rw [List.argmin_eq_none] at hnone
    rw [hnone] at hs
    exact absurd hs List.not_mem_nil

end Formula

open Formula

/-- The cyclic shifts `i ↦ i + r` of `Fin Q`. -/
def rotations (Q : ℕ) : List (Fin Q → Fin Q) := (List.finRange Q).map fun r i => i + r

/-- The shifts of two columns, each by its own cyclic shift. -/
def blockRotations (Q : ℕ) : List (Fin Q ⊕ Fin Q → Fin Q ⊕ Fin Q) :=
  (List.finRange Q).flatMap fun r₁ =>
    (List.finRange Q).map fun r₂ => Sum.map (fun i => i + r₁) fun i => i + r₂

theorem sum_rotate {Q : ℕ} [NeZero Q] (c : Fin Q → ℕ) (v : Fin Q) :
    ∑ r : Fin Q, c (v + r) = ∑ i, c i :=
  Fintype.sum_equiv (Equiv.addLeft v) _ _ fun _ => rfl

/-- **Cyclic relabeling.** Some rotation of `f` costs at most `S · leaves f / Q`, and
`bestRename` finds one. -/
theorem charge_bestRename_rotations {Q : ℕ} (c : Fin Q → ℕ) (f : Formula (Fin Q)) :
    Q * (bestRename (rotations Q) c f).charge c ≤ (∑ i, c i) * f.leaves := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    simp
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨r, hr⟩ := exists_charge_le (fun r : Fin Q => fun v => c (v + r)) (∑ i, c i)
    (fun v => (sum_rotate c v).le) f
  rw [Fintype.card_fin] at hr
  have hmem : (fun i : Fin Q => i + r) ∈ rotations Q :=
    List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
  have := charge_bestRename_le c f hmem
  calc Q * (bestRename (rotations Q) c f).charge c ≤ Q * f.charge (c ∘ fun i => i + r) :=
        Nat.mul_le_mul_left Q this
    _ ≤ _ := hr

/-- **Relabeling two columns.** Some pair of rotations of `f` costs at most `S · leaves f / Q`,
where `S` is the total cost of both columns, and `bestRename` finds one. -/
theorem charge_bestRename_blockRotations {Q : ℕ} (c : Fin Q ⊕ Fin Q → ℕ)
    (f : Formula (Fin Q ⊕ Fin Q)) :
    Q * (bestRename (blockRotations Q) c f).charge c ≤ (∑ i, c i) * f.leaves := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    simp
  have : NeZero Q := ⟨by omega⟩
  set S := ∑ i, c i
  have hS : ∀ j, (∑ r : Fin Q, c (Sum.inl (j + r))) ≤ S ∧ (∑ r : Fin Q, c (Sum.inr (j + r))) ≤ S := by
    intro j
    rw [sum_rotate (fun i => c (Sum.inl i)) j, sum_rotate (fun i => c (Sum.inr i)) j]
    have h := Fintype.sum_sum_type c
    constructor <;> omega
  obtain ⟨r, hr⟩ := exists_charge_le
    (fun r : Fin Q × Fin Q => c ∘ Sum.map (fun i => i + r.1) fun i => i + r.2) (Q * S)
    (fun v => by
      rw [Fintype.sum_prod_type]
      rcases v with j | j
      · simp only [Function.comp_apply, Sum.map_inl, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left Q (hS j).1
      · simp only [Function.comp_apply, Sum.map_inr]
        rw [Finset.sum_comm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left Q (hS j).2) f
  rw [Fintype.card_prod, Fintype.card_fin] at hr
  have hmem : Sum.map (fun i : Fin Q => i + r.1) (fun i => i + r.2) ∈ blockRotations Q :=
    List.mem_flatMap.mpr ⟨r.1, List.mem_finRange _,
      List.mem_map.mpr ⟨r.2, List.mem_finRange _, rfl⟩⟩
  have := charge_bestRename_le c f hmem
  have h2 : Q * (Q * (bestRename (blockRotations Q) c f).charge c) ≤ Q * (S * f.leaves) := by
    calc Q * (Q * (bestRename (blockRotations Q) c f).charge c)
        ≤ Q * Q * f.charge (c ∘ Sum.map (fun i => i + r.1) fun i => i + r.2) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_left _ this
      _ ≤ Q * S * f.leaves := hr
      _ = Q * (S * f.leaves) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hQ

/-- Rotating the inputs does not change the weight. -/
theorem weight_comp_rotate {Q : ℕ} [NeZero Q] (x : Fin Q → Bool) (r : Fin Q) :
    weight (x ∘ fun i => i + r) = weight x := by
  simp only [weight, Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ => rfl

end ExplicitMajority
