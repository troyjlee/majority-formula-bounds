import ExplicitMajority.Central.Parallel

/-!
# Mixing cannot increase the sum of absolute differences between prefixes

For interval sources the two endpoints are charged separately. All
distances here are in integers, before centering or taking moments.
-/

namespace ExplicitMajority.Central

open Finset Mixer Routing

variable {r : ℕ}

def distance (a b : Fin r → ℕ) : ℤ := ∑ k, |(a k:ℤ)-b k|

theorem distance_add (a b c d : Fin r → ℕ) :
    distance (fun k => a k + b k) (fun k => c k + d k) ≤ distance a c + distance b d := by
  rw [distance, distance, distance, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [Nat.cast_add, Nat.cast_add, add_sub_add_comm]
  exact abs_add_le _ _

def shuffle (π : ℕ → Equiv.Perm (Fin r)) := mixCount π (fun _ => 0)

theorem shuffle_mono (π : ℕ → Equiv.Perm (Fin r)) {a b : Fin r → ℕ}
    (h : ∀ j, a j ≤ b j) (k : Fin r) : shuffle π a k ≤ shuffle π b k := by
  unfold shuffle mixCount
  exact sum_le_sum fun j _ => card_le_card (filter_subset_filter _ (by
    intro i hi
    rw [mem_Ico] at hi ⊢
    exact ⟨hi.1,hi.2.trans_le (by simpa using h j)⟩))

theorem nonexpansion (π : ℕ → Equiv.Perm (Fin r)) (a b : Fin r → ℕ) :
    distance (shuffle π a) (shuffle π b) ≤ distance a b := by
  let c := fun j => min (a j) (b j)
  have hp (k) : |(shuffle π a k:ℤ) - shuffle π b k| ≤
      shuffle π a k + (shuffle π b k:ℤ) - 2*shuffle π c k := by
    have ha : shuffle π c k ≤ shuffle π a k := shuffle_mono _ (fun _ => min_le_left _ _) k
    have hb : shuffle π c k ≤ shuffle π b k := shuffle_mono _ (fun _ => min_le_right _ _) k
    rw [abs_le]; omega
  refine (sum_le_sum fun k _ => hp k).trans_eq ?_
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, shuffle, sum_mixCount]
  rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [c, abs_eq_max_neg]
  omega

theorem interval_eq (π : ℕ → Equiv.Perm (Fin r)) {a b : Fin r → ℕ} (h : ∀ k, a k ≤ b k)
    (j : Fin r) :
    (mixCount π a (fun k => b k - a k) j:ℤ) = (shuffle π b j:ℤ) - shuffle π a j := by
  have he := mixCount_add π (fun _ => 0) a (fun k => b k - a k) j
  simp only [zero_add, fun k => Nat.add_sub_of_le (h k)] at he
  rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add]
  exact congrArg (Nat.cast (R := ℤ)) he

theorem interval_distance (π : ℕ → Equiv.Perm (Fin r)) {a b c d : Fin r → ℕ}
    (h : ∀ k, a k ≤ b k) (g : ∀ k, c k ≤ d k) :
    distance (mixCount π a (fun k => b k - a k)) (mixCount π c (fun k => d k - c k)) ≤
      distance b d + distance a c := by
  refine le_trans ?_ (add_le_add (nonexpansion π b d) (nonexpansion π a c))
  rw [distance, distance, distance, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [interval_eq π h, interval_eq π g, sub_sub_sub_comm]
  exact abs_sub _ _

end ExplicitMajority.Central
