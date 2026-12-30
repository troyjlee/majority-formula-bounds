import ExplicitMajority.Printer.Builder

/-!
# From layered local templates to a circuit

The count pass tabulates leaf counts before padding. The emission pass substitutes
pointers and folds constants after padding. Its row bound charges each local gate
once regardless of its fan-out.
-/

namespace ExplicitMajority

theorem Formula.subst_twice {α β δ : Type} (f : Formula α) (σ : α → Formula β)
    (τ : β → Formula δ) : (f.subst σ).subst τ = f.subst (fun i => (σ i).subst τ) := by
  induction f <;> simp_all

theorem Formula.subst_vars {α : Type} (f : Formula α) : f.subst Formula.var = f := by
  induction f <;> simp_all

namespace Printer

/-- A layer describes each of its outputs by a local formula on the previous layer. -/
inductive Network (k : ℕ) : ℕ → Type
  | inputs : Network k k
  | layer {m r : ℕ} (prev : Network k m) (w : Fin r → Formula (Fin m)) : Network k r

namespace Network

variable {k m n : ℕ}

def unroll : {r : ℕ} → Network k r → Fin r → Formula (Fin k)
  | _, inputs => Formula.var
  | _, layer p w => fun i => (w i).subst p.unroll

def rows : {r : ℕ} → Network k r → ℕ
  | _, inputs => 0
  | _, layer p w => p.rows + ∑ i, (w i).size

/-- Evaluate the table once and look up its entries by index. -/
def tabulate {α : Type} (f : Fin m → α) : Fin m → α :=
  let xs := List.ofFn f
  fun i => xs[i.val]'(by simp [xs])

@[simp] theorem tabulate_eq {α : Type} (f : Fin m → α) : tabulate f = f := by
  funext i
  simp [tabulate]

def counts : {r : ℕ} → Network k r → Fin r → ℕ
  | _, inputs => fun _ => 1
  | _, layer p w =>
    let c := p.counts
    tabulate fun i => (w i).charge c

theorem counts_eq (p : Network k m) : p.counts = fun i => (p.unroll i).leaves := by
  induction p with
  | inputs => rfl
  | layer p w ih => simp only [counts, tabulate_eq, ih, unroll, Formula.leaves_subst]

def allocate (src : Fin k → Key) (start : Circuit n) :
    {r : ℕ} → Network k r → Circuit n × (Fin r → Key)
  | _, inputs => (start, src)
  | r, layer p w =>
    let a := p.allocate src start
    Key.bank a.2 a.1 r w

theorem allocate_spec (src : Fin k → Key) (start : Circuit n)
    (σ : Fin k → Formula (Fin n)) (h : ∀ i, Key.Represents start (src i) (σ i).simplify)
    (p : Network k m) :
    let z := p.allocate src start
    z.1.length ≤ start.length + p.rows ∧
      ∀ i, Key.Represents z.1 (z.2 i) ((p.unroll i).subst σ).simplify := by
  induction p with
  | inputs => exact ⟨le_rfl, h⟩
  | layer p w ih =>
    obtain ⟨hp, hv⟩ := ih
    obtain ⟨_, hlen, hrep⟩ := Key.bank_spec _ _ _ hv _ w
    refine ⟨?_, ?_⟩
    · simp only [allocate, rows]
      omega
    · intro i
      rw [unroll, Formula.subst_twice]
      exact hrep i

end Network

structure Plan (k : ℕ) where
  width : ℕ
  network : Network k width
  out : Formula (Fin width)

namespace Plan

variable {k n : ℕ}

def unroll (p : Plan k) := p.out.subst p.network.unroll

def rows (p : Plan k) := p.network.rows + p.out.size

def circuit (p : Plan k) (src : Fin k → Key) (n : ℕ) : Circuit n :=
  let a := p.network.allocate src (Key.inputs n)
  let z := Key.add a.2 a.1 p.out
  Key.finish z.1 z.2

theorem circuit_spec (p : Plan k) (src : Fin k → Key) (σ : Fin k → Formula (Fin n))
    (h : ∀ i, Key.Represents (Key.inputs n) (src i) (σ i).simplify) :
    (p.circuit src n).tree 0 = (p.unroll.subst σ).simplify ∧
      (p.circuit src n).length ≤ n + p.rows + 1 := by
  obtain ⟨hlen, hv⟩ := p.network.allocate_spec src _ σ h
  obtain ⟨_, hl, he⟩ := Key.add_spec _ _ _ hv p.out
  rw [unroll, Formula.subst_twice]
  refine ⟨he.finish_eq, (Key.finish_length _ _).trans ?_⟩
  have h0 : (Key.inputs n).length = n := List.length_ofFn
  unfold rows
  omega

def direct (f : Formula (Fin n)) : Plan n := ⟨n, .inputs, f⟩

theorem direct_spec (f : Formula (Fin n)) :
    ((direct f).circuit Key.index n).tree 0 = f.simplify ∧
    ((direct f).circuit Key.index n).length ≤ n + f.size + 1 := by
  have h := (direct f).circuit_spec Key.index (n := n) Formula.var (fun i => Key.index_valid i)
  simpa only [direct, unroll, Network.unroll, Formula.subst_vars, rows, Network.rows, zero_add] using h

end Plan

end Printer

end ExplicitMajority
