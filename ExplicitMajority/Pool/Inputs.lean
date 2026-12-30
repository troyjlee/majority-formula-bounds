import ExplicitMajority.Pool.Slots
import ExplicitMajority.Pool.Drift

/-!
# Inputs to the first comparison

The center and each present nearby side level have their own collection of
types on each sign. A profile records sorted mark lengths for the analysis.
The row permutations use the dimensions and the graphs alone.
-/

namespace ExplicitMajority.Pool

open Side Global Global.Scale Round Finset Mixer Routing

abbrev Graphs := ∀ w : ℕ, Reader.Graph w

def Good (G : Graphs) := ∀ w, 0 < w → Spectral (G w)

structure Batch (w : ℕ) where
  types : ℕ
  data : Fin types → Profile w

def copyBits (l : ℕ) := Schedule.Exact.bits l (Schedule.Exact.copyExp l)
def mult (l i : ℕ) := factor (widthBits l i) (copyBits l)
def width (l r i : ℕ) := r*mult l i
def laneBits (l i : ℕ) := min (widthBits l i) (copyBits l)

theorem mult_pos (l i : ℕ) : 0 < mult l i := Nat.two_pow_pos _

theorem width_eq (l r i : ℕ) :
    width l r i = max r (r*S l i / Schedule.Exact.copies l) :=
  split_max r (widthBits l i) (copyBits l)

theorem width_mul (l r i : ℕ) : width l r i * 2^(laneBits l i) = r*S l i :=
  split_width r (widthBits l i) (copyBits l)

structure Sources (r n : ℕ) (w : Fin n → ℕ) where
  center : Batch r
  side : (i : Fin n) → Batch (w i)

abbrev Inputs (l r t : ℕ) :=
  Sources r (used l t) (fun i => width l r (i.val+1))

variable {l r t q : ℕ} {b : Bool} {y : Fin (size l r t) → Bool}

namespace Inputs

variable (P : Inputs l r t)

structure Valid (q : ℕ) (b : Bool) (y : Fin (size l r t) → Bool) : Prop where
  types : P.center.types ≤ q
  room : height P.center.data ≤ P₀ l
  budget : charge P.center.data ≤ r*A l
  centerMarks : marks P.center.data = inside b y 0
  sideTypes : ∀ i, (P.side i).types ≤ q
  lists : ∀ i j, ((P.side i).data j).shape.lists ≤ width l r (i.val+1)
  sideRoom : ∀ i, fineHeight (P.side i).data (2^laneBits l (i.val+1)) ≤ Ps l
  sideMarks : ∀ i, marks (P.side i).data = Round.marks b y i.val

variable (G : Graphs)

def centerCounts :=
  count P.center.data (rowPerm (G r) (Nat.clog 2 (P₀ l)))

def perm (i : Fin (used l t)) :=
  let σ := G (width l r (i.val+1))
  twoResPerm σ σ (laneBits l (i.val+1)) (3*l)

def sideCounts (i : Fin (used l t)) :=
  group (finProdFinEquiv (m := r) (n := mult l (i.val+1)))
    (count (P.side i).data (perm G i))

def part : Option (Fin (used l t)) → Fin r → ℕ
  | none => P.centerCounts G
  | some i => P.sideCounts G i

def total (j : Fin r) := ∑ i, P.part G i j

theorem total_eq (j : Fin r) : P.total G j =
    P.centerCounts G j + ∑ i, P.sideCounts G i j := by
  rw [total, Fintype.sum_option]
  rfl

theorem part_sum (hp : P.Valid q b y) :
    ∑ j, P.total G j = inside b y (used l t) := by
  simp only [total_eq, sum_add_distrib, centerCounts, count_sum, hp.centerMarks]
  rw [sum_comm (s := (univ : Finset (Fin r))), inside_sum b y (used l t)]
  congr 1
  exact sum_congr rfl fun i _ => (group_sum _ _).trans
    ((count_sum (P.side i).data _).trans (hp.sideMarks i))

theorem center_le (hp : P.Valid q b y) : inside b y 0 ≤ r*A l :=
  hp.centerMarks ▸ (marks_le P.center.data).trans hp.budget

theorem side_sum (hl : 4096 ≤ l) (hs : SideBounds y) :
    (∑ i : Fin (used l t), Round.marks b y i.val) * U l * (H l-1) ≤ r*A l := by
  have hb := (tail b y hs 0).sharp hl
  simp only [_root_.min_zero, pow_zero, mul_one] at hb
  have ht := beyond_sum b y 0 (used l t)
  simp only [zero_add, ← Fin.sum_univ_eq_sum_range] at ht
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hb

/-- The sharper mean bound, without dividing by any of the integer parameters. -/
theorem mean (hl : 4096 ≤ l) (hp : P.Valid q b y) (hs : SideBounds y) :
    (∑ j, P.total G j) * U l * (H l-1) ≤ r*A l * U l * (H l-1) + r*A l := by
  rw [P.part_sum G hp, inside_sum, add_mul, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (P.center_le hp)))
    (side_sum (b := b) hl hs)

theorem total_le (hl : 4096 ≤ l) (hp : P.Valid q b y) (hs : SideBounds y) :
    (∑ j, P.total G j) ≤ 2*(r*A l) := by
  rw [P.part_sum G hp, inside_sum, two_mul]
  apply Nat.add_le_add (P.center_le hp)
  refine le_trans ?_ (side_sum (b := b) hl hs)
  exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
    (Nat.le_mul_of_pos_right _ (by have := two_le_H hl; omega))

theorem side_rows (hl : 4096 ≤ l) (hp : P.Valid q b y) (i : Fin (used l t)) :
    ∀ j, ((P.side i).data j).shape.rows ≤ 2^(laneBits l (i.val+1)+3*l) := by
  intro j
  apply (fine_rows _ (Nat.two_pow_pos _) (hp.sideRoom i) j).trans
  rw [pow_add, mul_comm]
  have h := (sizes hl).2.2.2.2
  rw [← pow_mul, mul_comm l] at h
  exact Nat.mul_le_mul_left _ h

theorem width_pos (hr : 0 < r) (i : ℕ) : 0 < width l r i := Nat.mul_pos hr (mult_pos _ _)

theorem side_variance (hl : 4096 ≤ l) (hr : 0 < r) (hg : Good G)
    (hp : P.Valid q b y) (i : Fin (used l t)) :
    variation (fineCounts (P.side i).data (perm G i) (2^laneBits l (i.val+1)))
      (Round.marks b y i.val) ≤
    q * (144 * (((3*l : ℕ):ℝ)+1)^5 + 1) * Round.marks b y i.val := by
  have hz := width_pos (l := l) hr (i.val+1)
  have hv := fine_all (P.side i).data (G _) (G _) hz (hg _ hz)
    (η := laneBits l (i.val+1)) (s := 3*l) (P.side_rows hl hp i)
  rw [charge_of_fit _ (hp.lists i) hz, hp.sideMarks, Fintype.card_fin] at hv
  apply hv.trans
  gcongr
  exact hp.sideTypes i

end Inputs
end ExplicitMajority.Pool
