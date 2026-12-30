import ExplicitMajority.Central.Network
import ExplicitMajority.Central.Excess

/-!
# The two signs of permanent output at a pass
-/

namespace ExplicitMajority.Central

open Finset Pool Routing Schedule.Exact

variable {α : Type} {n : ℕ} (c : α → ℕ) (B : Lists α n) (L K V : ℕ)

def endRow (L K V : ℕ) := max V (max L K)

def tailRanks (h : Bool) :=
  deliver c B L K (fun _ _ _ _ => (0 : Fin 1)) V (endRow L K V) h 0

theorem no_tail (S : Sheet n) (k : Fin n) :
    survAbove (S.A L k) (S.F K k) (endRow L K V) = 0 ∧
    sSurvAbove (S.A L k) (S.F K k) (endRow L K V) = 0 := by
  have ha : (S.A L k).natAbs ≤ L := natAbs_clipSigned_le _ _ _
  have hf : (S.F K k).natAbs ≤ K := natAbs_clipSigned_le _ _ _
  have h1 : (S.A L k).natAbs ≤ endRow L K V :=
    ha.trans ((le_max_left _ K).trans (le_max_right _ _))
  have h2 : (S.F K k).natAbs ≤ endRow L K V :=
    hf.trans ((le_max_right L _).trans (le_max_right _ _))
  have h := survAbove_le (S.A L k) (S.F K k) (endRow L K V)
  rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2, zero_add] at h
  have hs := abs_sSurvAbove_le (S.A L k) (S.F K k) (endRow L K V)
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at hs
  exact ⟨Nat.eq_zero_of_le_zero h, abs_nonpos_iff.mp hs⟩

theorem tails (x : α → Bool) :
    let S := read x B
    let a : ℝ := count x false (tailRanks c B L K V false)
    let b : ℝ := count x true (tailRanks c B L K V true)
    a + b = ∑ k, (survAbove (S.A L k) (S.F K k) V:ℝ) ∧
    a - b = ∑ k, (sSurvAbove (S.A L k) (S.F K k) V:ℝ) := by
  let S := read x B
  let π : Edge n 1 := fun _ _ _ _ => 0
  have h : V ≤ endRow L K V := le_max_left _ _
  have hu := pile_mass π (S.A L) (S.F K) h
  have hs := pile_signed π (S.A L) (S.F K) h
  simp only [Fin.sum_univ_one, fun k => (no_tail L K V S k).1,
    fun k => (no_tail L K V S k).2, Nat.cast_zero, Int.cast_zero, sum_const_zero, sub_zero] at hu hs
  simp only [tailRanks, deliver_count]
  exact ⟨hu,hs⟩

def excessRanks (h : Bool) :=
  collect fun k =>
    overflow c h L (B false h k) ++ overflow c h K (B true h k)

theorem excessRanks_count (x : α → Bool) (h : Bool) (hl : 1 ≤ L) (hk : 1 ≤ K) :
    count x h (excessRanks c B L K h) =
      ∑ k, (((read x B).main h k - L) + ((read x B).aux h k - K)) := by
  rw [count, excessRanks, value_collect]
  refine sum_congr rfl fun k _ => ?_
  rw [← count, count_append, overflow_count _ _ _ hl, overflow_count _ _ _ hk]
  rfl

def output (h : Bool) := tailRanks c B L K V h ++ excessRanks c B L K h

theorem output_count (x : α → Bool) (hl : 1 ≤ L) (hk : 1 ≤ K) :
    let S := read x B
    let a : ℝ := count x false (output c B L K V false)
    let b : ℝ := count x true (output c B L K V true)
    a + b = (∑ k, (survAbove (S.A L k) (S.F K k) V:ℝ)) +
      ∑ k, ((capExcess (S.main false k) (S.main true k) L:ℝ) +
        capExcess (S.aux false k) (S.aux true k) K) ∧
    a - b = (∑ k, (sSurvAbove (S.A L k) (S.F K k) V:ℝ)) +
      ∑ k, ((sCapExcess (S.main false k) (S.main true k) L:ℝ) +
        sCapExcess (S.aux false k) (S.aux true k) K) := by
  obtain ⟨hu,hs⟩ := tails c B L K V x
  simp only [output, count_append, excessRanks_count _ _ _ _ _ _ hl hk, capExcess, sCapExcess,
    Nat.cast_sum, Nat.cast_add, Int.cast_sub, Int.cast_natCast, sum_add_distrib, sum_sub_distrib]
  constructor
  · rw [← hu]; ring
  · rw [← hs]; ring

end ExplicitMajority.Central
