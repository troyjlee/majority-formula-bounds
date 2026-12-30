import ExplicitMajority.Printer.Generator

/-!
# Charging the shared table to variable occurrences

A live reference pays for a gate only if both arguments are live. This bounds
space even for local formulas containing arbitrary numbers of constants.
The charges are taken before padding, just as in the round lemma.
-/

namespace ExplicitMajority.Printer

open Formula

namespace Key

variable {n : ℕ} {α : Type}

def live : Key → ℕ
  | bit _ => 0
  | ref _ => 1

theorem insert_cost (d : Bool) (c : Circuit n) (x y : Key) :
    (insert d c x y).1.length + (insert d c x y).2.live ≤ c.length + x.live + y.live := by
  cases x with
  | bit b => cases b <;> cases d <;> cases y <;> simp [insert,live]
  | ref i =>
    cases y with
    | bit b => cases b <;> cases d <;> simp [insert,live]
    | ref j => simp [insert,live]

theorem add_cost (ptr : α → Key) (c : Circuit n) (f : Formula α) :
    (add ptr c f).1.length + (add ptr c f).2.live ≤
      c.length + f.charge (fun i => (ptr i).live) := by
  induction f generalizing c with
  | var | const => simp [add, live]
  | and f g ihf ihg | or f g ihf ihg =>
    have ha := ihf c
    have hb := ihg (add ptr c f).1
    simp only [add, charge]
    apply (insert_cost _ _ _ _).trans
    omega

theorem bank_cost (ptr : α → Key) (c : Circuit n) (m : ℕ) (w : Fin m → Formula α)
    (u : α → ℕ) (h : ∀ i, (ptr i).live ≤ u i) :
    let z := bank ptr c m w
    z.1.length ≤ c.length + ∑ i, ((w i).charge u : ℕ) ∧
      ∀ i, (z.2 i).live ≤ (w i).charge u := by
  induction m generalizing c with
  | zero => simp [bank]
  | succ m ih =>
    have ha := (add_cost ptr c (w 0)).trans (Nat.add_le_add_left (charge_mono h _) _)
    have hc : c.length ≤ (add ptr c (w 0)).1.length := by
      have hlen (f : Formula α) (a : Circuit n) : a.length ≤ (add ptr a f).1.length := by
        induction f generalizing a with
        | var | const => exact le_rfl
        | and f g hf hg | or f g hf hg =>
          apply (hf a).trans
          apply (hg (add ptr a f).1).trans
          simp only [add]
          unfold insert
          split <;> simp
      exact hlen _ _
    obtain ⟨hb,hh⟩ := ih (add ptr c (w 0)).1 (fun i => w i.succ)
    simp only [bank, Fin.sum_univ_succ]
    refine ⟨by omega, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; omega
    | succ i => rw [Fin.cons_succ]; exact hh i

end Key

namespace Network

variable {k n m : ℕ}

def mass : {r : ℕ} → Network k r → ℕ
  | _, .inputs => 0
  | _, .layer p w => p.mass + ∑ i, ((w i).charge p.counts : ℕ)

theorem allocate_cost (src : Fin k → Key) (c : Circuit n) (p : Network k m) :
    let a := p.allocate src c
    a.1.length ≤ c.length + p.mass ∧ ∀ i, (a.2 i).live ≤ p.counts i := by
  induction p with
  | inputs =>
    refine ⟨le_refl _, fun i => ?_⟩
    change (src i).live ≤ 1
    cases src i <;> simp [Key.live]
  | layer p w ih =>
    obtain ⟨ha,hb⟩ := ih
    obtain ⟨h1,h2⟩ := Key.bank_cost _ (p.allocate src c).1 _ w _ hb
    simp only [allocate, mass, counts, tabulate_eq]
    exact ⟨h1.trans (by rw [← add_assoc]; exact Nat.add_le_add_right ha _), h2⟩

end Network

theorem Plan.circuit_cost {k n : ℕ} (p : Plan k) (src : Fin k → Key) :
    (p.circuit src n).length ≤ n + p.network.mass + p.unroll.leaves + 1 := by
  let a := p.network.allocate src (Key.inputs n)
  obtain ⟨ha,hb⟩ := p.network.allocate_cost src (Key.inputs n)
  have hz := (Key.add_cost a.2 a.1 p.out).trans
    (Nat.add_le_add_left (charge_mono hb _) _)
  apply (Key.finish_length _ _).trans
  rw [Plan.unroll, leaves_subst, ← Network.counts_eq]
  have hl : a.1.length ≤ n + p.network.mass := by simpa [a, Key.inputs] using ha
  exact Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) (hz.trans (Nat.add_le_add_right hl _))) _

end ExplicitMajority.Printer
