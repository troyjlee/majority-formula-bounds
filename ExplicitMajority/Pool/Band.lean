import ExplicitMajority.Pool.Deal

/-!
# Exact conservation and mixing for a padded band

The selector is independent of marks and costs. Summing any additive price
that vanishes on the padding counts every original slot once.
-/

namespace ExplicitMajority.Pool

open Routing Mixer Finset

variable {r : ℕ} {α : Type} {M : Type} [AddCommMonoid M]

theorem sum_padded {h n d : ℕ} (hle : h ≤ n*d) (f : Fin h → M) :
    (∑ i : Fin n, ∑ j : Fin d, if h' : i.val*d+j.val < h then f ⟨_,h'⟩ else 0) = ∑ i, f i := by
  let F : ℕ → M := fun t => if ht : t < h then f ⟨t,ht⟩ else 0
  have hz : (∑ t ∈ Ico h (n*d), F t) = 0 := sum_eq_zero fun t ht => by
    simp [F, not_lt.mpr (mem_Ico.mp ht).1]
  have he : (∑ t ∈ range (n*d), F t) = ∑ i : Fin h, f i := by
    rw [← sum_range_add_sum_Ico F hle, hz, add_zero, ← Fin.sum_univ_eq_sum_range]
    simp [F]
  rw [sum_range_mul] at he
  simp_rw [← Fin.sum_univ_eq_sum_range] at he
  exact he

namespace Shape

variable (S : Shape r)

def shuffle (π : ℕ → Equiv.Perm (Fin r)) (pad : α) (x : Fin S.k → Fin S.h → α)
    (k : Fin r) (i : Fin S.rows) := S.place pad x i ((π i.val).symm k)

theorem shuffle_sum (π : ℕ → Equiv.Perm (Fin r)) (pad : α) (x : Fin S.k → Fin S.h → α)
    (f : α → M) (hp : f pad = 0) :
    (∑ j, ∑ i, f (S.shuffle π pad x j i)) = ∑ j, ∑ i, f (x j i) := by
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ k, ∑ e, f (S.place pad x i (S.col (k,e))) := by
      apply sum_congr rfl
      intro i _
      rw [← Fintype.sum_prod_type (f := fun p => f (S.place pad x i (S.col p)))]
      exact ((π i.val).symm.sum_comp (fun j => f (S.place pad x i j))).trans
        (S.col.sum_comp (fun j => f (S.place pad x i j))).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← Equiv.sum_comp S.order (fun i => f (x k i))]
      apply Eq.trans _ (sum_padded S.rows_ge (fun i => f (x k (S.order i))))
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      simp only [place, atSlot, Equiv.symm_apply_apply]
      by_cases hz : i.val*S.d + e.val < S.h <;> simp [hz,hp]

theorem sum_length (a : Fin S.k → ℕ) (ha : ∀ i, a i ≤ S.h) :
    ∑ j, S.lengthAt a j = ∑ i, a i := by
  rw [← S.col.sum_comp (S.lengthAt a), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  have he (e : Fin S.d) :
      S.lengthAt a (S.col (k,e)) = ∑ i : Fin S.rows,
        if i.val*S.d+e.val < a k then 1 else 0 := by
    have h := S.length_le ha (S.col (k,e))
    have he := Init.count_band 0 _ _ h
    simp only [Nat.zero_le, true_and, Nat.sub_zero] at he
    refine he.symm.trans (sum_congr rfl fun i _ => ?_)
    simp only [lengthAt, Equiv.symm_apply_apply, lt_cdiv_iff S.dp]
    split_ifs <;> omega
  simp_rw [he]
  rw [sum_comm]
  have hh := sum_padded ((ha k).trans S.rows_ge) (fun _ => (1 : ℕ))
  simpa using hh

def count (π : ℕ → Equiv.Perm (Fin r)) (a : Fin S.k → ℕ) :=
  mixCount π (fun _ => 0) (S.lengthAt a)

theorem count_sum (π : ℕ → Equiv.Perm (Fin r)) (a : Fin S.k → ℕ) (ha : ∀ i, a i ≤ S.h) :
    ∑ j, S.count π a j = ∑ i, a i := by rw [count, sum_mixCount, sum_length _ _ ha]

theorem count_eval (π : ℕ → Equiv.Perm (Fin r)) {pad : α} {mark : α → Bool}
    (hp : mark pad = false) {x : Fin S.k → Fin S.h → α} {a : Fin S.k → ℕ}
    (hx : S.Ordered mark x a) (k : Fin r) :
    weight (fun i => mark (S.shuffle π pad x k i)) = S.count π a k := by
  simp only [shuffle, S.prefix_at hp hx]
  exact Init.mixed_weight π _ (S.length_le hx.1) k

theorem variance (σ : Global.Reader.Graph r) (hs : Spectral σ) {p : ℕ} (hp : S.rows ≤ p)
    (a : Fin S.k → ℕ) (ha : ∀ i, a i ≤ S.h) :
    ∑ j, ((S.count (rowPerm σ (Nat.clog 2 p)) a j:ℝ) - (∑ i, a i : ℕ) / r)^2 ≤
      144 * ((Nat.clog 2 p:ℝ)+1)^5 * (∑ i, a i : ℕ) := by
  have hm := mixer_band σ hs (p := p) (b := 0) (fun _ => 0) (S.lengthAt a)
    (.inl (fun _ _ => rfl)) (fun j => by rw [zero_add]; exact (S.length_le ha j).trans hp)
  rw [S.sum_length a ha] at hm
  exact hm

end Shape
end ExplicitMajority.Pool
