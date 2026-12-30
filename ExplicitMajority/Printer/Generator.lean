import ExplicitMajority.Printer.Network
import ExplicitMajority.Global.Assembly

/-!
# The shared circuit generator for the global construction

Stage preparation uses tabulated leaf counts on the padded variables. The choice
of a threshold affects only the pointers into this network. Assembly never calls
the specification that unfolds the entire formula. Correctness holds for arbitrary
round wiring and does not need the estimates on the round.
-/

namespace ExplicitMajority.Global

open Printer Formula

def padKey (n C k : ℕ) (s : Fin (2*C)) : Key :=
  if h : s.val < n then Key.index (n := n) ⟨s.val, h⟩ else .bit (decide (s.val < n + (C-k)))

theorem padKey_valid (n C k : ℕ) (s : Fin (2*C)) :
    Key.Represents (Key.inputs n) (padKey n C k s) (padSubst n C k s).simplify := by
  unfold padKey padSubst
  split
  · exact Key.index_valid _
  · rfl

namespace Construction

variable {P : Params} (K : Construction P)

abbrev Layers (t : ℕ) := (ℓ : K.Lay) × Network (2 * P.cap t) (K.size ℓ)

def prepare (t : ℕ) : ℕ → K.Layers t
  | 0 => ⟨K.initLay t, .layer .inputs (K.initWiring t)⟩
  | s+1 =>
    let a := prepare t s
    let c := a.2.counts
    ⟨K.roundLay a.1 c, .layer a.2 (K.roundWiring a.1 c)⟩

theorem stage_prepare (t s : ℕ) :
    K.stage t s = ⟨(K.prepare t s).1, (K.prepare t s).2.unroll⟩ := by
  induction s with
  | zero =>
    simp only [stage, prepare, Network.unroll, Formula.subst_vars]
  | succ s ih =>
    rw [stage, ih, prepare]
    simp only [Network.unroll]
    rw [Network.counts_eq]
    rfl

def plan (t : ℕ) : Plan (2 * P.cap t) :=
  let a := K.prepare t t
  ⟨K.size a.1, a.2, K.readout a.1 a.2.counts⟩

theorem unroll_plan (t : ℕ) : (K.plan t).unroll = K.padded t := by
  rw [padded, K.stage_prepare]
  simp only [plan, Plan.unroll, Network.counts_eq]
  rfl

/-- Assemble the actual shared table directly from the layer templates. -/
def circuit (n : ℕ) (j : Fin n) : Circuit n :=
  let t := P.rounds n
  (K.plan t).circuit (padKey n (P.cap t) (j.val + 1)) n

theorem circuit_spec (n : ℕ) (j : Fin n) :
    (K.circuit n j).tree 0 = (K.build n j).simplify ∧
    (K.circuit n j).length ≤ n + (K.plan (P.rounds n)).rows + 1 := by
  have h := (K.plan (P.rounds n)).circuit_spec _ _ (padKey_valid n _ (j.val + 1))
  rw [K.unroll_plan] at h
  exact h

end Construction

namespace Scheme

variable (S : Scheme)

def circuit (q : Query) : Circuit q.1 :=
  if S.cutoff ≤ q.1 then (S.construction q.1).circuit q.1 q.2
  else (Plan.direct (naiveBuilder q.1 q.2)).circuit Key.index q.1

def rowBound (q : Query) : ℕ :=
  let t := (S.params q.1).rounds q.1
  let nodes := if S.cutoff ≤ q.1 then ((S.construction q.1).plan t).rows
    else (naiveBuilder q.1 q.2).size
  q.1 + nodes + 1

theorem circuit_spec (q : Query) :
    (S.circuit q).tree 0 = (S.build q.1 q.2).simplify ∧ (S.circuit q).length ≤ S.rowBound q := by
  unfold circuit build rowBound
  split
  · exact (S.construction _).circuit_spec _ _
  · exact Plan.direct_spec _

/-- Concrete binary word supplied to the fixed unfolding machine. -/
def code (q : Query) := (S.circuit q).compile

theorem code_length (q : Query) : (S.code q).length ≤
    S.rowBound q * (2 * S.rowBound q * (Printer.width q.1 + 5) + 20) + 8 := by
  apply (S.circuit q).length_compile.trans
  have := (S.circuit_spec q).2
  gcongr

theorem print_steps (q : Query) :
    Unfold.machine.Computes .tape .result (S.code q) (Printer.output S.build q)
      (24 * ((S.code q).length + 1) * (2 * (S.build q.1 q.2).leaves + 1) +
        (S.code q).length + 2) := by
  have h := (S.circuit q).computes
  rw [(S.circuit_spec q).1] at h
  apply Runs.mono h
  have he := size_le_of_normal (normal_simplify (S.build q.1 q.2))
  have hl := leaves_simplify_le (S.build q.1 q.2)
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  omega

/-- Running-time obligation for the concrete generator, in binary stack steps. -/
def GenerationTime : Prop :=
  ∃ (A : Program Unfold.Stack) (i : Unfold.Stack) (p : Polynomial ℕ),
    ∀ q : Query, A.Computes i .tape (encodeQuery q) (S.code q) (p.eval (encodeQuery q).length)

theorem polyCircuit (h : S.GenerationTime) : Printer.PolyCircuit S.build := by
  obtain ⟨A, i, p, ha⟩ := h
  exact ⟨S.circuit, A, i, p, fun q => ⟨(S.circuit_spec q).1, ha q⟩⟩

/-- Assembling this specific generator with the machine proves the three claims
for the same builder. The hypotheses refer to the scheme and its generator. -/
theorem explicit_of_generator (hv : S.Valid) (hc : S.Costs) (ht : S.GenerationTime) :
    Correct S.build ∧ LeafExponent S.build alpha ∧ PolyPrinter S.build :=
  ⟨S.correct hv, S.leafExponent hv hc, (S.polyCircuit ht).polyPrinter (S.leafExponent hv hc)⟩

end Scheme

end ExplicitMajority.Global
