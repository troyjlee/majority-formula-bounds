import ExplicitMajority.Pool.Gate

/-!
# Compiling fine columns

Use the same raw labels as the first comparison. Each type is padded
through its final lane block. The array has exactly Ps positions per
fine column after the final padding.
-/

namespace ExplicitMajority.Pool

open Global.Scale Routing Side Finset

variable {α : Type} {z H l r i : ℕ}

namespace Layer

variable (L : Layer α z)

def fines (π : ℕ → Equiv.Perm (Fin z)) (pad : α) (H : ℕ) (k : Fin (z*H)) :=
  let p := finProdFinEquiv.symm k
  collect fun i => collect fun b =>
    List.ofFn ((L.shape i).lane π pad (L.read i b) p.1 p.2)

theorem fine_length (π : ℕ → Equiv.Perm (Fin z)) (pad : α) (mark : α → Bool)
    (k : Fin (z*H)) (hz : 0 < z) (ht : ∀ i, (L.shape i).lists ≤ z) :
    (L.fines π pad H k).length = fineHeight (L.batch mark).data H := by
  simp only [fines, length_collect, List.length_ofFn, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, single_band hz (ht _), one_mul]
  rfl

theorem fine_count (π : ℕ → Equiv.Perm (Fin z)) {pad : α} {mark : α → Bool}
    (hp : mark pad = false) (ho : L.Sorted mark) (k : Fin (z*H)) :
    value (unitMark mark) (L.fines π pad H k) = fineCounts (L.batch mark).data π H k := by
  obtain ⟨⟨j,e⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [fines, Equiv.symm_apply_apply, value_collect, value_ofFn, fineCounts, batch]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  exact (weight_sum mark _).symm.trans ((L.shape i).lane_eval π hp (ho i b) j e)

theorem fine_cost (π : ℕ → Equiv.Perm (Fin z)) (pad : α) (hH : 0 < H)
    (f : α → ℕ) (hp : f pad = 0) :
    (∑ k, value f (L.fines π pad H k)) = L.cost f := by
  rw [← finProdFinEquiv.sum_comp (fun k => value f (L.fines π pad H k)),
    Fintype.sum_prod_type]
  simp only [fines, Equiv.symm_apply_apply, value_collect, value_ofFn, cost]
  simp_rw [sum_comm (s := (univ : Finset (Fin H))) (t := (univ : Finset (Fin L.types)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_comm (s := (univ : Finset (Fin H)))
    (t := (univ : Finset (Fin (L.shape i).g)))]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (L.shape i).lane_sum π hH pad _ f hp

end Layer

def sideIndex (l r i : ℕ) : Fin (width l r i * 2^laneBits l i) ≃ Fin (r*S l i) :=
  finCongr (width_mul l r i)

def sidePerm (G : Graphs) (l r i : ℕ) :=
  let σ := G (width l r i)
  twoResPerm σ σ (laneBits l i) (3*l)

variable (G : Graphs) (L : Layer α (width l r i))

def sideWire (pad : α) (k : Fin (r*S l i)) (t : Fin (Ps l)) :=
  sample (L.fines (sidePerm G l r i) pad (2^laneBits l i) ((sideIndex l r i).symm k)) pad t

theorem side_cost (pad : α) (f : α → ℕ) (hp : f pad = 0) :
    (∑ k, ∑ t, f (sideWire G L pad k t)) ≤ L.cost f := by
  rw [← L.fine_cost (sidePerm G l r i) pad (Nat.two_pow_pos (laneBits l i)) f hp,
    ← (sideIndex l r i).symm.sum_comp (fun k =>
      value f (L.fines (sidePerm G l r i) pad (2^laneBits l i) k))]
  exact sum_le_sum fun k _ => sample_le f _ pad hp _

def sideArray (pad : α) (mark : α → Bool) (k : Fin (r*S l i)) (t : Fin (Ps l)) :=
  mark (sideWire G L pad k t)

theorem side_count {pad : α} {mark : α → Bool} (hp : mark pad = false)
    (ho : L.Sorted mark) (hr : 0 < r) (ht : ∀ j, (L.shape j).lists ≤ width l r i)
    (hf : fineHeight (L.batch mark).data (2^laneBits l i) ≤ Ps l) (k : Fin (r*S l i)) :
    weight (sideArray G L pad mark k) =
    fineCounts (L.batch mark).data (sidePerm G l r i) (2^laneBits l i)
      ((sideIndex l r i).symm k) := by
  have hz : unitMark mark pad = 0 := by simp [unitMark, hp]
  unfold sideArray sideWire
  rw [weight_sum, sample_sum _ _ _ hz, L.fine_count _ hp ho]
  rw [L.fine_length _ _ mark _ (Inputs.width_pos hr i) ht]
  exact hf

end ExplicitMajority.Pool
