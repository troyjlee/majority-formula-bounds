import ExplicitMajority.Printer.Storage

/-!
# Controlling intermediate storage from the local charges

Every live reference in the circuit is backed by a leaf occurrence before
padding. This gives a bound on all layers, including those which are discarded
by the final readout.
-/

namespace ExplicitMajority.Global.Construction

open Printer Formula

variable {P : Params} (K : Construction P)

def total (t s : ℕ) := ∑ i, ((K.stage t s).2 i).leaves

theorem total_eq (t s : ℕ) : K.total t s = ∑ i, (K.prepare t s).2.counts i := by
  rw [total, K.stage_prepare, Network.counts_eq]

theorem mass_eq (t s : ℕ) :
    (K.prepare t s).2.mass = ∑ j ∈ Finset.range (s+1), K.total t j := by
  induction s with
  | zero =>
    rw [Finset.sum_range_one, total_eq]
    simp only [prepare, Network.mass, Network.counts, Network.tabulate_eq, zero_add]
    rfl
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih, total_eq, prepare]
    simp only [Network.mass, Network.counts, Network.tabulate_eq]

theorem circuit_length (n : ℕ) (j : Fin n) :
    let t := P.rounds n
    (K.circuit n j).length ≤ n + (∑ s ∈ Finset.range (t+1), K.total t s) + (K.padded t).leaves + 1 := by
  intro t
  have h := (K.plan t).circuit_cost (padKey n (P.cap t) (j.val+1)) (n := n)
  rw [K.unroll_plan] at h
  change _ ≤ n + (K.prepare t t).2.mass + _ + 1 at h
  rw [K.mass_eq] at h
  exact h

theorem stages_le {κ μ : ℝ}
    (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) {n C : ℕ} (hn : 1 ≤ n) (hb : P.B ≤ n)
    (hd : P.d ≤ P.B^4) (hm : μ ≤ (P.B:ℝ)^32) (hi : κ * P.P₀ ≤ (P.B:ℝ)^C)
    {s : ℕ} (hs : s ≤ P.rounds n) :
    (((P.B*P.d:ℕ):ℝ)*μ)^s * (κ * P.cap (P.rounds n)) ≤ (n:ℝ)^(76+C) := by
  have h1 : 1 ≤ P.B := by have := P.two_le_B; omega
  have hp : P.B^P.rounds n ≤ n^2 := (P.pow_rounds_le hn).trans
    ((Nat.mul_le_mul_left _ hb).trans_eq (sq n).symm)
  have hm' : (((P.B*P.d:ℕ):ℝ)*μ) ≤ (P.B:ℝ)^37 := by
    rw [Nat.cast_mul]
    have h : (P.d:ℝ) ≤ (P.B:ℝ)^4 := by exact_mod_cast hd
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hm hμ
      (by positivity)).trans_eq (by ring)
  have h1' : (1:ℝ) ≤ P.B := by exact_mod_cast h1
  have hp' : (P.B:ℝ)^P.rounds n ≤ (n:ℝ)^2 := by exact_mod_cast hp
  have hg : (((P.B*P.d:ℕ):ℝ)*μ)^s ≤ ((n:ℝ)^2)^37 := by
    apply (pow_le_pow_left₀ (by positivity) hm' s).trans
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ h1' hs).trans hp') _
  rw [Params.cap, Nat.cast_mul P.P₀, Nat.cast_pow, ← mul_assoc κ]
  have hc' : (P.B:ℝ)^C ≤ (n:ℝ)^C :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _
  apply (mul_le_mul hg (mul_le_mul (hi.trans hc') hp' (by positivity) (by positivity))
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

/-- A single power bounds the table and the counts used by the choice of rotations. -/
theorem space {κ μ : ℝ} {ρ : K.Lay → ℝ} (hc : K.CostBound κ μ ρ)
    (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) {n C : ℕ} (hn : 2 ≤ n) (hb : P.B ≤ n)
    (hd : P.d ≤ P.B^4) (hm : μ ≤ (P.B:ℝ)^32) (hi : κ * P.P₀ ≤ (P.B:ℝ)^C)
    (hρ : ∀ a, 0 ≤ ρ a) (hr : ρ (K.finalLay n) ≤ (n:ℝ)^140) :
    (∀ s ≤ P.rounds n, K.total (P.rounds n) s ≤ n^(76+C)) ∧
    ∀ j : Fin n, (K.circuit n j).length ≤ n^(220+C) := by
  let t := P.rounds n
  have he {i : ℕ} (h : i ≤ t) := stages_le hκ hμ (show 1 ≤ n by omega) hb hd hm hi h
  have hcost (s : ℕ) (hs : s ≤ t) : K.total t s ≤ n^(76+C) := by
    have h := (K.stage_cost hc hμ t s).trans (he hs)
    unfold total
    simpa only [← Nat.cast_sum, ← Nat.cast_pow, Nat.cast_le] using h
  refine ⟨hcost, fun j => ?_⟩
  have hp : (K.padded t).leaves ≤ n^(216+C) := by
    have h := (K.leaves_padded_le hc hμ hρ t).trans (show _ ≤ (n:ℝ)^(216+C) by
      rw [mul_assoc]
      exact (mul_le_mul hr (he (le_refl t)) (by positivity) (by positivity)).trans_eq
        (by ring))
    exact_mod_cast h
  have ht : t ≤ n := Nat.find_min' (P.exists_le_cap n)
    ((Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left P.two_le_B n)).trans
      (Nat.le_mul_of_pos_left _ P.one_le_P₀))
  have hs : ∑ s ∈ Finset.range (t+1), K.total t s ≤ n^(216+C) := by
    apply (Finset.sum_le_card_nsmul _ _ (n^(76+C)) (fun i h =>
      hcost i (Nat.le_of_lt_succ (Finset.mem_range.mp h)))).trans
    rw [Finset.card_range, smul_eq_mul]
    have htt : t+1 ≤ n^140 := le_trans (show t+1 ≤ n^2 by nlinarith)
      (Nat.pow_le_pow_right (by omega) (by decide))
    exact (Nat.mul_le_mul_right _ htt).trans_eq (by rw [← pow_add]; congr 1; omega)
  have h1 : n ≤ n^(216+C) := Nat.le_self_pow (by omega) _
  have hu : 4*n^(216+C) ≤ n^(220+C) := by
    rw [show 220+C = 4+(216+C) by omega, pow_add n 4 (216+C)]
    exact Nat.mul_le_mul_right _ ((show 4 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hn 4))
  apply (K.circuit_length n j).trans
  change n + (∑ s ∈ Finset.range (t+1), K.total t s) + (K.padded t).leaves + 1 ≤ _
  omega

end ExplicitMajority.Global.Construction
