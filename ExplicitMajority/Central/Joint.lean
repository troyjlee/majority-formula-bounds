import ExplicitMajority.Central.Parallel
import ExplicitMajority.Central.Bands

/-!
# Two paired intervals together with one ordinary delayed prefix

This is the complete list of sources of one sign and one lane at pass three.
-/

namespace ExplicitMajority.Central

open Finset Routing Mixer Global.Scale

variable {r w s l : ℕ}

def joint (s w : ℕ) (h : Bool) (A F : Fin r → ℤ) (a f : ℤ) (d : Fin r → ℕ) : Bands r where
  depth := s
  bits := s
  ordinary := 1
  special := 2
  start _ _ := 0
  len _ := d
  anchor _ := 0
  lo := ![fun k => lowEnd w (A k) (F k), fun k => lowEnd w (F k) (A k)]
  hi := ![fun k => highEnd w h (A k) (F k), fun k => highEnd w h (F k) (A k)]
  left := ![lowEnd w a f, lowEnd w f a]
  right := ![highEnd w h a f, highEnd w h f a]

theorem joint_valid (h : Bool) (A F : Fin r → ℤ) (a f : ℤ) {d : Fin r → ℕ}
    (hs : s+1 ≤ 7*T l) (hw : w ≤ 2^s) (hd : ∀ k, d k ≤ 2^s) :
    (joint s w h A F a f d).Valid l := by
  have ht : 3 ≤ T l ^ 2 := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left (two_le_T l) _)
  refine ⟨le_rfl, ht, hs, fun _ => .inl (fun _ _ => rfl), fun _ => hd, ?_, ?_, ?_, ?_⟩
  · intro b k
    change Fin 2 at b
    fin_cases b <;> exact (ends w h _ _).1
  · intro b k
    change Fin 2 at b
    fin_cases b <;> exact (ends w h _ _).2.trans hw
  · intro b
    change Fin 2 at b
    fin_cases b <;> exact (show lowEnd w _ _ ≤ w from min_le_right _ _).trans hw
  · intro b
    change Fin 2 at b
    fin_cases b <;> exact (ends w h _ _).2.trans hw

theorem joint_mixed (σ : Fin 3 → Equiv.Perm (Fin r)) (s w : ℕ) (h : Bool) (A F : Fin r → ℤ)
    (a f : ℤ) (d : Fin r → ℕ) (k : Fin r) :
    (joint s w h A F a f d).mixed σ k =
      (rowPair (rowPerm σ s) w h A F k + rowPair (rowPerm σ s) w h F A k) +
      mixCount (rowPerm σ s) (fun _ => 0) d k := by
  simp only [Bands.mixed, joint]
  rw [add_comm]
  rfl

noncomputable def endpoint (w : ℕ) (h : Bool) (A F a f : ℤ) :=
  |(highEnd w h A F:ℝ) - highEnd w h a f| + |(lowEnd w A F:ℝ) - lowEnd w a f|

theorem endpoint_le (w : ℕ) (h : Bool) (A F a f : ℤ) :
    endpoint w h A F a f + endpoint w h F A f a ≤ (bandDev 0 w A F a f:ℝ) := by
  have hv (x y z t : ℕ) :
      (familyDev 0 w x y z t:ℝ) = |((min x w:ℕ):ℝ) - min z w| +
        |((min (min x y) w:ℕ):ℝ) - min (min z t) w| := by
    simp only [familyDev, sliceMarks, _root_.min_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_natAbs,
      Int.cast_abs, Int.cast_sub, Int.cast_natCast]
  have hp (x y u v : ℤ) : endpoint w h x y u v ≤
      (familyDev 0 w x.toNat (-y).toNat u.toNat (-v).toNat:ℝ) +
      familyDev 0 w (-y).toNat x.toNat (-v).toNat u.toNat := by
    cases h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [hv]; exact le_rfl
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [hv, min_comm (-y).toNat x.toNat, min_comm (-v).toNat u.toNat]
      exact le_rfl
  simp only [bandDev, Nat.cast_add]
  exact (add_le_add (hp A F a f) (hp F A f a)).trans_eq (by ring)

theorem joint_charge (s w : ℕ) (h : Bool) (A F : Fin r → ℤ) (a f : ℤ) (d : Fin r → ℕ) :
    (joint s w h A F a f d).charge ≤ (∑ j, (d j:ℝ)) +
      ∑ j, (bandDev 0 w (A j) (F j) a f:ℝ) := by
  rw [Bands.charge]
  erw [Fin.sum_univ_one, Fin.sum_univ_two]
  refine add_le_add le_rfl ?_
  simp only [← sum_add_distrib]
  exact sum_le_sum fun j _ => endpoint_le w h (A j) (F j) a f

end ExplicitMajority.Central
