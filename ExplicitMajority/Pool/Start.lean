import ExplicitMajority.Pool.Price

/-!
# The first round uses the two sorted half-columns from initialization

Both signs use one type with r lists. Only the high side is reversed.
The column labels partition the input wires exactly.
-/

namespace ExplicitMajority.Pool

open Finset Global Round Side Formula

variable {l r p j : ℕ}

theorem Shape.Ordered.weight_eq {α : Type} {S : Shape r} {mark : α → Bool}
    {x : Fin S.k → Fin S.h → α} {a : Fin S.k → ℕ}
    (hx : S.Ordered mark x a) (k : Fin S.k) :
    weight (fun i => mark (x k i)) = a k := by
  rw [weight, card_filter, ← Equiv.sum_comp S.order]
  simp only [hx.2, decide_eq_true_eq]
  simpa using Init.count_band 0 _ _ (hx.1 k)

abbrev startShape (p r : ℕ) (b : Bool) : Shape r :=
  ⟨1,r,1,p,b,one_pos,one_pos,mul_one _,.inl rfl⟩

def half (b : Bool) (t : Fin p) : Fin (2*p) :=
  if b then ⟨t.val, by omega⟩ else ⟨p+t.val, by omega⟩

def startLayer (p r : ℕ) (b : Bool) : Layer (Formula (Fin (2*(p*r)))) r where
  types := 1
  shape _ := startShape p r b
  read _ _ k i := .var (Init.address p r (k,half b i))

theorem no_side (i : Fin (used l 0)) : False := by
  have := i.isLt
  simp [used, levels] at this

def start (l r : ℕ) (b : Bool) : Columns l r 0 (Fin (size l r 0)) :=
  ⟨startLayer (P₀ l) r b, fun i => (no_side i).elim⟩

def halfMarks (p : ℕ) (b : Bool) (a : Fin r → ℕ) (k : Fin r) :=
  if b then p-a k else a k-p

theorem sorted_half (b : Bool) (a : Fin r → ℕ) (ha : ∀ k, a k ≤ 2*p) :
    (startShape p r b).Ordered (flag b (Init.sorted p r a))
      (fun k i => .var (Init.address p r (k,half b i))) (halfMarks p b a) := by
  constructor
  · intro k
    have := ha k
    change (if b then p-a k else a k-p) ≤ p
    split <;> omega
  intro k
  change ∀ t : Fin p, flag b (Init.sorted p r a)
    (.var (Init.address p r (k,half b ((startShape p r b).order t)))) =
      decide (t.val < halfMarks p b a k)
  cases b <;> intro t <;>
    simp [startShape, Shape.order, half, flag, Init.sorted, halfMarks, Fin.val_rev]
  · omega
  · rw [← decide_not, decide_eq_decide]
    omega

theorem start_lengths (b : Bool) (a : Fin r → ℕ) (ha : ∀ k, a k ≤ 2*p)
    (i : Fin 1) (e : Fin 1) :
    (startLayer p r b).lengths (flag b (Init.sorted p r a)) i e = halfMarks p b a :=
  funext fun k => (sorted_half b a ha).weight_eq k

theorem start_sorted (b : Bool) {y : Fin (size l r 0) → Bool} (hy : Init.Budget l r y) :
    (start l r b).Sorted (flag b y) := by
  obtain ⟨⟨a,ha,rfl⟩,_⟩ := hy
  refine ⟨?_,fun i => (no_side i).elim⟩
  intro i e
  change (startShape (P₀ l) r b).Ordered _ _
    ((startLayer (P₀ l) r b).lengths (flag b (Init.sorted (P₀ l) r a)) i e)
  erw [start_lengths b a ha i e]
  exact sorted_half b a ha

theorem start_marks (b : Bool) {y : Fin (size l r 0) → Bool} (hy : Init.Budget l r y) :
    marks ((start l r b).inputs (flag b y)).center.data = inside b y 0 := by
  obtain ⟨⟨a,ha,rfl⟩,_⟩ := hy
  have he := partition b (t := 0) (l := l) (r := r) (Init.sorted (P₀ l) r a) 0
  have hz := beyond_last b (t := 0) (l := l) (r := r) (Init.sorted (P₀ l) r a)
  rw [levels, mul_zero] at hz
  rw [hz, add_zero, high] at he
  erw [he, Init.low _ ha, Init.high]
  change (∑ i : Fin 1, ∑ e : Fin 1, ∑ k : Fin r,
    (startLayer (P₀ l) r b).lengths (flag b (Init.sorted (P₀ l) r a)) i e k) = _
  simp only [start_lengths b a ha]
  cases b <;> simp [halfMarks]

theorem start_valid (b : Bool) {y : Fin (size l r 0) → Bool} (hy : Init.Budget l r y) :
    ((start l r b).inputs (flag b y)).Valid (Scale.T l^j) b y := by
  refine ⟨?_, ?_, ?_, start_marks b hy, fun i => (no_side i).elim,
    fun i => (no_side i).elim, fun i => (no_side i).elim, fun i => (no_side i).elim⟩
  · exact Nat.one_le_pow _ _ (by have := Scale.two_le_T l; omega)
  · change (∑ _ : Fin 1, 1 * Routing.cdiv (P₀ l) 1) ≤ P₀ l
    simp [Routing.cdiv]
  · have h : charge ((start l r b).inputs (flag b y)).center.data =
        marks ((start l r b).inputs (flag b y)).center.data :=
      sum_congr rfl fun _ _ => one_mul _
    rw [h, start_marks b hy]
    have he := partition b y 0
    rw [high] at he
    cases b
    · simp only [Bool.false_eq_true, ite_false] at he
      exact (Nat.le_add_right _ _).trans (he.le.trans hy.2.1.le)
    · simp only [ite_true] at he
      exact (Nat.le_add_right _ _).trans (he.le.trans hy.2.2.le)

theorem sum_half (f : Fin (2*p) → ℕ) :
    (∑ i, f (half false i)) + (∑ i, f (half true i)) = ∑ i, f i := by
  let e := finCongr (show p+p = 2*p by omega)
  rw [← e.sum_comp f, Fin.sum_univ_add, add_comm]
  rfl

theorem layer_price (c : Fin (2*(p*r)) → ℕ) (b : Bool) :
    (startLayer p r b).cost (Formula.charge c) =
      ∑ k : Fin r, ∑ i : Fin p, c (Init.address p r (k,half b i)) := by
  change (∑ _ : Fin 1, ∑ _ : Fin 1, ∑ k : Fin r, ∑ i : Fin p,
    c (Init.address p r (k,half b i))) = _
  simp

theorem start_cost (c : Fin (size l r 0) → ℕ) :
    (start l r false).cost (Formula.charge c) + (start l r true).cost (Formula.charge c) =
      ∑ i, c i := by
  have he (b : Bool) : (start l r b).cost (Formula.charge c) =
      (startLayer (P₀ l) r b).cost (Formula.charge c) := by
    rw [Wiring.cost, sum_eq_zero (fun i _ => (no_side i).elim), add_zero]
    rfl
  rw [he, he]
  clear he
  revert c
  change ∀ d : Fin (2*(P₀ l*r)) → ℕ,
    (startLayer (P₀ l) r false).cost (Formula.charge d) +
      (startLayer (P₀ l) r true).cost (Formula.charge d) = ∑ i, d i
  intro d
  rw [layer_price, layer_price, ← sum_add_distrib, ← (Init.address _ _).sum_comp d,
    Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => sum_half (fun i => d (Init.address _ _ (k,i)))

end ExplicitMajority.Pool
