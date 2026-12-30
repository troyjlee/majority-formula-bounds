import ExplicitMajority.Init.Columns
import ExplicitMajority.Side.Scales
import ExplicitMajority.Routing.TwoRes

/-!
# Cyclic placement of one type of sorted lists

A band contains k equally long lists on r = k d columns. List j occupies
columns (j,e) for e < d. Reversing a suffix list makes its marks a prefix.
Complete the last row with correct constants before permuting it, so it belongs
to the same anchored interval as the earlier rows.
-/

namespace ExplicitMajority.Pool

open Routing Finset

/-- A single type, presented as g bands of k lists of length h.
Either the type fits in one band or each list has its own column. -/
structure Shape (r : ℕ) where
  g : ℕ
  k : ℕ
  d : ℕ
  h : ℕ
  reverse : Bool
  gp : 0 < g
  dp : 0 < d
  width : k*d = r
  single : g = 1 ∨ d = 1

namespace Shape

variable {r : ℕ} (S : Shape r)

def lists := S.g * S.k
def rows := cdiv S.h S.d
def height := S.g * S.rows

/-- The cyclic indexing actually used in a band. -/
def col : Fin S.k × Fin S.d ≃ Fin r :=
  finProdFinEquiv.trans (finCongr S.width)

def order : Equiv.Perm (Fin S.h) := if S.reverse then Fin.revPerm else Equiv.refl _

theorem rows_ge : S.h ≤ S.rows * S.d := (cdiv_le_iff S.dp).mp le_rfl

theorem rows_lt : S.rows * S.d < S.h + S.d := (Side.up_bounds S.h S.dp).2

theorem height_le : S.height * r ≤ S.lists * S.h + r := by
  have hr : S.rows * S.d < S.h + S.d := S.rows_lt
  have he : S.height * r = S.lists * (S.rows * S.d) := by
    unfold height lists
    exact (congrArg (fun a => S.g * S.rows * a) S.width.symm).trans (by ring)
  rw [he]
  rcases S.single with hg|hd
  · apply (Nat.mul_le_mul_left _ hr.le).trans
    rw [mul_add, lists, hg, one_mul, S.width]
  · rw [hd, mul_one] at hr
    rw [hd, mul_one]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hr)).trans (Nat.le_add_right _ _)

theorem factor : S.g*r = max r S.lists := by
  have h : r ≤ S.g*r := Nat.le_mul_of_pos_left _ S.gp
  rcases S.single with hg|hd
  · have h' : S.lists ≤ r := by
      rw [lists, hg, one_mul]
      exact (Nat.le_mul_of_pos_right _ S.dp).trans_eq S.width
    rw [max_eq_left h', hg, one_mul]
  · have he : S.k = r := by simpa [hd] using S.width
    rw [lists, he, max_eq_right h]

/-- Build the two orientations of the deal whenever the two counts divide one another. -/
def make (r M h : ℕ) (rev : Bool) (hr : 0 < r) (hm : 0 < M) (hdiv : M ∣ r ∨ r ∣ M) :
    Shape r :=
  if hx : M ∣ r then
    ⟨1, M, r/M, h, rev, one_pos, Nat.div_pos (Nat.le_of_dvd hr hx) hm,
      Nat.mul_div_cancel' hx, .inl rfl⟩
  else
    let hy := hdiv.resolve_left hx
    ⟨M/r, r, 1, h, rev, Nat.div_pos (Nat.le_of_dvd hm hy) hr, one_pos,
      mul_one _, .inr rfl⟩

theorem make_spec (r M h : ℕ) (rev : Bool) (hr : 0 < r) (hm : 0 < M)
    (hdiv : M ∣ r ∨ r ∣ M) :
    let z := make r M h rev hr hm hdiv
    z.lists = M ∧ z.h = h ∧ z.reverse = rev := by
  unfold make
  split
  · simp [lists]
  · rename_i hx
    exact ⟨Nat.div_mul_cancel (hdiv.resolve_left hx),rfl,rfl⟩

theorem dyadic {a b : ℕ} : (2:ℕ)^a ∣ 2^b ∨ (2:ℕ)^b ∣ 2^a :=
  (le_total a b).imp (Nat.pow_dvd_pow 2) (Nat.pow_dvd_pow 2)

/-- A raw list index or a padding constant. This function has no Boolean input. -/
def atSlot (i : Fin S.rows) (j : Fin r) : Option (Fin S.k × Fin S.h) :=
  let p := S.col.symm j
  let z := i.val*S.d + p.2.val
  if hz : z < S.h then some (p.1, S.order ⟨z,hz⟩) else none

def place {α : Type} (pad : α) (x : Fin S.k → Fin S.h → α) (i : Fin S.rows) (j : Fin r) :=
  match S.atSlot i j with
  | none => pad
  | some (k,t) => x k t

def lengthAt (a : Fin S.k → ℕ) (j : Fin r) :=
  let p := S.col.symm j
  cdiv (a p.1 - p.2.val) S.d

theorem length_le {a : Fin S.k → ℕ} (ha : ∀ i, a i ≤ S.h) (j : Fin r) :
    S.lengthAt a j ≤ S.rows :=
  cdiv_mono S.dp ((Nat.sub_le _ _).trans (ha _))

/-- Each list can be a prefix or a suffix, with the orientation fixed by the type. -/
def Ordered {α : Type} (mark : α → Bool) (x : Fin S.k → Fin S.h → α) (a : Fin S.k → ℕ) :=
  (∀ j, a j ≤ S.h) ∧ ∀ j t, mark (x j (S.order t)) = decide (t.val < a j)

theorem prefix_at {α : Type} {pad : α} {mark : α → Bool} (hp : mark pad = false)
    {x : Fin S.k → Fin S.h → α} {a : Fin S.k → ℕ} (hx : S.Ordered mark x a)
    (i : Fin S.rows) (j : Fin r) :
    mark (S.place pad x i j) = decide (i.val < S.lengthAt a j) := by
  let p := S.col.symm j
  have ha := hx.1 p.1
  have he : i.val < S.lengthAt a j ↔ i.val*S.d + p.2.val < a p.1 := by
    change i.val < cdiv (a p.1 - p.2.val) S.d ↔ _
    rw [lt_cdiv_iff S.dp]
    omega
  simp only [place, atSlot, he]
  by_cases h : i.val*S.d + p.2.val < S.h
  · rw [dite_eq_left h]
    exact hx.2 p.1 ⟨_,h⟩
  · rw [dite_eq_right h, decide_eq_false (by omega)]
    exact hp

end Shape
end ExplicitMajority.Pool
