import ExplicitMajority.Pool.Layer

/-!
# Executable pooled columns

The selector enumerates the center, then every intermediate column of
the designated group at each of the present nearby levels. The cap tree
may read the same slots in fine-lane order instead.
-/

namespace ExplicitMajority.Pool

open Round Side Finset Mixer

variable {α M : Type} [AddCommMonoid M] {l r t n : ℕ}

structure SourceLayers (α : Type) (r n : ℕ) (w : Fin n → ℕ) where
  center : Layer α r
  side : (i : Fin n) → Layer α (w i)

abbrev Wiring (α : Type) (l r t : ℕ) :=
  SourceLayers α r (used l t) (fun i => width l r (i.val+1))

def maxHeight (l t : ℕ) :=
  P₀ l + Ps l * ∑ i : Fin (used l t), S l (i.val+1)

theorem maxHeight_le (hl : 4096 ≤ l) (t : ℕ) : maxHeight l t ≤ (2^l)^6 := by
  have hz : used l t ≤ 2*depth l := (min_le_right _ _).trans (by omega)
  have h := kept_bound hl hz 1
  unfold slots at h
  rw [← Fin.sum_univ_eq_sum_range (fun i => S l (i+1))] at h
  unfold maxHeight
  omega

theorem height_fine {ι : Type} [Fintype ι] {H : ℕ} (X : ι → Profile r)
    (hr : 0 < r) (hH : 0 < H) (ht : ∀ i, (X i).shape.lists ≤ r) :
    height X ≤ fineHeight X H * H := by
  rw [height, fineHeight, sum_mul]
  apply sum_le_sum
  intro i _
  rw [Shape.height, single_band hr (ht i), one_mul]
  exact (X i).shape.laneRows_ge hH

namespace Wiring

variable (W : Wiring α l r t) (G : Graphs)

def inputs (mark : α → Bool) : Inputs l r t :=
  ⟨W.center.batch mark, fun i => (W.side i).batch mark⟩

def Sorted (mark : α → Bool) : Prop :=
  W.center.Sorted mark ∧ ∀ i, (W.side i).Sorted mark

def near (pad : α) (i : Fin (used l t)) (j : Fin r) :=
  collect fun e : Fin (mult l (i.val+1)) =>
    (W.side i).column (Inputs.perm G i) pad (finProdFinEquiv (j,e))

def column (pad : α) (j : Fin r) :=
  W.center.column (rowPerm (G r) (Nat.clog 2 (P₀ l))) pad j ++
    collect (fun i => W.near G pad i j)

def cost (f : α → M) := W.center.cost f + ∑ i, (W.side i).cost f

theorem near_cost (pad : α) (f : α → M) (hp : f pad = 0) (i : Fin (used l t)) :
    (∑ j, value f (W.near G pad i j)) = (W.side i).cost f := by
  simp only [near, value_collect]
  rw [← (W.side i).column_cost (Inputs.perm G i) pad f hp]
  exact ((Fintype.sum_prod_type (fun p : Fin r × Fin (mult l (i.val+1)) =>
    value f ((W.side i).column (Inputs.perm G i) pad (finProdFinEquiv p)))).symm.trans
    (finProdFinEquiv.sum_comp (fun k =>
      value f ((W.side i).column (Inputs.perm G i) pad k))))

theorem column_value (pad : α) (f : α → M) (j : Fin r) :
    value f (W.column G pad j) =
    value f (W.center.column (rowPerm (G r) (Nat.clog 2 (P₀ l))) pad j) +
      ∑ i, value f (W.near G pad i j) := by
  rw [column, ← value_collect]
  simp [value]

theorem column_cost (pad : α) (f : α → M) (hp : f pad = 0) :
    (∑ j, value f (W.column G pad j)) = W.cost f := by
  simp only [column_value, sum_add_distrib, cost, W.center.column_cost _ _ f hp]
  rw [sum_comm (s := (univ : Finset (Fin r)))]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => W.near_cost G pad f hp i)

theorem column_count {pad : α} {mark : α → Bool} (hp : mark pad = false) (ho : W.Sorted mark)
    (j : Fin r) : value (unitMark mark) (W.column G pad j) = (W.inputs mark).total G j := by
  rw [column_value, Inputs.total_eq, W.center.column_count _ hp ho.1]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [near, value_collect]
  exact sum_congr rfl fun e _ => (W.side i).column_count _ hp (ho.2 i) _

theorem near_length (pad : α) (j : Fin r) (i : Fin (used l t)) (hr : 0 < r)
    {q : ℕ} {b : Bool} {mark : α → Bool} {y : Fin (size l r t) → Bool}
    (hp : (W.inputs mark).Valid q b y) :
    (W.near G pad i j).length ≤ Ps l * S l (i.val+1) := by
  let X := (W.side i).batch mark
  have hx : height X.data ≤ Ps l * 2^laneBits l (i.val+1) :=
    (height_fine X.data (Inputs.width_pos hr _) (Nat.two_pow_pos _) (hp.lists i)).trans
      (Nat.mul_le_mul_right _ (hp.sideRoom i))
  have he : mult l (i.val+1)*2^laneBits l (i.val+1) = S l (i.val+1) := by
    simpa [width] using width_mul l 1 (i.val+1)
  rw [near, length_collect]
  have hb : (∑ _ : Fin (mult l (i.val+1)), height X.data) =
      mult l (i.val+1)*height X.data := by simp
  refine le_trans ?_ ((Nat.mul_le_mul_left _ hx).trans_eq (by rw [mul_left_comm, he]))
  rw [← hb]
  exact le_of_eq (sum_congr rfl fun e _ => (W.side i).column_length _ pad mark _)

theorem column_length (pad : α) (j : Fin r) (hr : 0 < r)
    {q : ℕ} {b : Bool} {mark : α → Bool} {y : Fin (size l r t) → Bool}
    (hp : (W.inputs mark).Valid q b y) : (W.column G pad j).length ≤ maxHeight l t := by
  rw [column, List.length_append, Layer.column_length _ _ _ mark, length_collect, maxHeight, mul_sum]
  exact Nat.add_le_add hp.room (sum_le_sum fun i _ => W.near_length G pad j i hr hp)

end Wiring
end ExplicitMajority.Pool
