import ExplicitMajority.Pool.Estimate

/-!
# Consecutive copies inside a list

Copies preserve the orientation and the list multiplicity, and multiply
the volume, number of marks, charge and every additive input price by n.
-/

namespace ExplicitMajority.Pool

open Finset

variable {n h r : ℕ} {α M ι : Type} [AddCommMonoid M] [Fintype ι]

theorem div_rev (hn : 0 < n) (i : Fin (h*n)) :
    i.rev.divNat = i.divNat.rev := by
  apply Fin.ext
  change i.rev.val/n = i.divNat.rev.val
  rw [Fin.val_rev, Fin.val_rev]
  have hi : i.val/n < h := i.divNat.isLt
  have hm := Nat.mul_le_mul_right n hi
  have hl := Nat.div_mul_le_self i.val n
  have hu := Nat.div_add_mod' i.val n
  have hr := Nat.mod_lt i.val hn
  change _ = h - (i.val/n+1)
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, Nat.add_mul, one_mul]
    omega
  · rw [Nat.add_mul, Nat.sub_mul, Nat.add_mul, one_mul]
    rw [Nat.succ_mul] at hm
    omega

theorem copies_sum (x : Fin h → α) (f : α → M) (n : ℕ) :
    ∑ i : Fin (h*n), f (x i.divNat) = n • ∑ i, f (x i) := by
  have he := finProdFinEquiv.symm.sum_comp (fun p : Fin h × Fin n => f (x p.1))
  rw [Fintype.sum_prod_type, sum_comm] at he
  simpa only [sum_const, card_univ, Fintype.card_fin, finProdFinEquiv_symm_apply] using he

namespace Shape

variable (S : Shape r)

abbrev expand (n : ℕ) : Shape r := { S with h := S.h*n }

theorem ordered_copies (hn : 0 < n) {mark : α → Bool}
    {x : Fin S.k → Fin S.h → α} {a : Fin S.k → ℕ} (hx : S.Ordered mark x a) :
    (S.expand n).Ordered mark (fun j i => x j (Fin.divNat (m := S.h) (n := n) i))
      (fun j => a j*n) := by
  refine ⟨fun j => Nat.mul_le_mul_right _ (hx.1 j), ?_⟩
  intro j i
  have he : Fin.divNat (m := S.h) (n := n) ((S.expand n).order i) =
      S.order (Fin.divNat (m := S.h) (n := n) i) := by
    cases hv : S.reverse
    · simp [expand, order, hv]
    · simpa [expand, order, hv] using div_rev hn (show Fin (S.h*n) from i)
  dsimp only
  rw [he, hx.2]
  simp only [Fin.divNat, Nat.div_lt_iff_lt_mul hn]

end Shape

namespace Profile

def expand (X : Profile r) (n : ℕ) : Profile r :=
  ⟨X.shape.expand n, fun b j => X.a b j * n,
    fun b j => Nat.mul_le_mul_right _ (X.bound b j)⟩

theorem marks_expand (X : Profile r) (n : ℕ) : (X.expand n).marks = X.marks*n := by
  simp only [marks, expand, sum_mul]
  rfl

theorem charge_expand (X : Profile r) (n : ℕ) : (X.expand n).charge = X.charge*n := by
  rw [charge, marks_expand, charge, mul_assoc]
  rfl

end Profile

variable (X : ι → Profile r)

theorem marks_expand (n : ℕ) : marks (fun i => (X i).expand n) = marks X*n := by
  simp only [marks, Profile.marks_expand, sum_mul]

theorem charge_expand (n : ℕ) : charge (fun i => (X i).expand n) = charge X*n := by
  simp only [charge, Profile.charge_expand, sum_mul]

theorem volume_expand (n : ℕ) : volume (fun i => (X i).expand n) = volume X*n := by
  unfold volume
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end ExplicitMajority.Pool
