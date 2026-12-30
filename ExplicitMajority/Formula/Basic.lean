import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Monotone formulas

`Formula α` is the type of monotone Boolean formulas over variables of type `α`: binary trees
whose leaves are variables or Boolean constants and whose inner nodes are fan-in-two AND and OR
gates. This is the model of the manuscript `explicit-majority-formulas.tex` (Section 1): the
size of a formula is its number of variable leaves, `leaves`; constant leaves are free.

* `eval x f` is the value of `f` at the assignment `x`.
* `leaves f` counts the variable occurrences of `f`. `charge w f` charges an occurrence of the
  variable `i` the weight `w i`, so `leaves f = charge (fun _ => 1) f` (`leaves_eq_charge`).
* `subst σ f` replaces every occurrence of a variable `i` by the formula `σ i`. The identity
  `charge_subst` says that the weighted cost of the substituted formula is the cost of `f` when
  each occurrence of `i` is charged the cost of `σ i`. Every occurrence is charged, so a variable
  that occurs twice in `f` pays for two copies of `σ i`.
* `bigOr` and `bigAnd` fold a list with OR and AND. They add no constant leaf unless the list is
  empty (the empty OR is `false`, the empty AND is `true`).
* `dual f` exchanges AND with OR and negates the constants; it computes `x ↦ ¬ f (¬ x)`.
-/

namespace ExplicitMajority

/-- Monotone formulas with fan-in-two AND and OR gates over variables of type `α`. -/
inductive Formula (α : Type*) where
  /-- A variable leaf. -/
  | var (i : α) : Formula α
  /-- A constant leaf. -/
  | const (b : Bool) : Formula α
  /-- Binary AND. -/
  | and (f g : Formula α) : Formula α
  /-- Binary OR. -/
  | or (f g : Formula α) : Formula α
  deriving DecidableEq, Repr

namespace Formula

variable {α β : Type*}

/-- The value of a formula at the assignment `x`. -/
@[simp] def eval (x : α → Bool) : Formula α → Bool
  | var i => x i
  | const b => b
  | and f g => eval x f && eval x g
  | or f g => eval x f || eval x g

/-- The number of variable leaves. Constant leaves are not counted. -/
@[simp] def leaves : Formula α → ℕ
  | var _ => 1
  | const _ => 0
  | and f g => leaves f + leaves g
  | or f g => leaves f + leaves g

/-- Weighted leaf cost: an occurrence of the variable `i` costs `w i`, a constant costs `0`. -/
@[simp] def charge {M : Type*} [AddCommMonoid M] (w : α → M) : Formula α → M
  | var i => w i
  | const _ => 0
  | and f g => charge w f + charge w g
  | or f g => charge w f + charge w g

/-- Replace every occurrence of the variable `i` by the formula `σ i`. -/
@[simp] def subst (σ : α → Formula β) : Formula α → Formula β
  | var i => σ i
  | const b => .const b
  | and f g => .and (subst σ f) (subst σ g)
  | or f g => .or (subst σ f) (subst σ g)

/-- Rename the variables along `g`. -/
def rename (g : α → β) (f : Formula α) : Formula β :=
  f.subst fun i => .var (g i)

theorem leaves_eq_charge (f : Formula α) : f.leaves = f.charge fun _ => 1 := by
  induction f <;> simp_all

theorem eval_subst (x : β → Bool) (σ : α → Formula β) (f : Formula α) :
    (f.subst σ).eval x = f.eval fun i => (σ i).eval x := by
  induction f <;> simp_all

/-- **Weighted substitution identity** (plan, first milestone). Charging the substituted formula
with `w` is the same as charging each occurrence of `i` in `f` the cost of `σ i`. -/
theorem charge_subst {M : Type*} [AddCommMonoid M] (w : β → M) (σ : α → Formula β)
    (f : Formula α) : (f.subst σ).charge w = f.charge fun i => (σ i).charge w := by
  induction f <;> simp_all

/-- The unweighted case of `charge_subst`. -/
theorem leaves_subst (σ : α → Formula β) (f : Formula α) :
    (f.subst σ).leaves = f.charge fun i => (σ i).leaves := by
  induction f <;> simp_all

/-- The cost is monotone in natural-number weights. -/
theorem charge_mono {w w' : α → ℕ} (h : ∀ i, w i ≤ w' i) (f : Formula α) :
    f.charge w ≤ f.charge w' := by
  induction f with
  | var i => exact h i
  | const b => exact Nat.le_refl _
  | and f g ihf ihg => exact Nat.add_le_add ihf ihg
  | or f g ihf ihg => exact Nat.add_le_add ihf ihg

@[simp] theorem eval_rename (x : β → Bool) (g : α → β) (f : Formula α) :
    (f.rename g).eval x = f.eval fun i => x (g i) := by
  simp [rename, eval_subst]

@[simp] theorem leaves_rename (g : α → β) (f : Formula α) : (f.rename g).leaves = f.leaves := by
  rw [rename, leaves_subst, leaves_eq_charge]
  rfl

/-- Monotone formulas compute monotone functions. -/
theorem eval_mono {x y : α → Bool} (hxy : ∀ i, x i = true → y i = true) (f : Formula α) :
    f.eval x = true → f.eval y = true := by
  induction f with
  | var i => exact hxy i
  | const b => exact id
  | and f g ihf ihg =>
    simp only [eval, Bool.and_eq_true]
    exact fun h => ⟨ihf h.1, ihg h.2⟩
  | or f g ihf ihg =>
    simp only [eval, Bool.or_eq_true]
    exact fun h => h.imp ihf ihg

/-! ### Folding lists -/

/-- The OR of the nonempty list `f :: fs`, nested to the right, with no constant leaf. -/
def orCons (f : Formula α) : List (Formula α) → Formula α
  | [] => f
  | g :: gs => .or f (orCons g gs)

/-- The AND of the nonempty list `f :: fs`, nested to the right, with no constant leaf. -/
def andCons (f : Formula α) : List (Formula α) → Formula α
  | [] => f
  | g :: gs => .and f (andCons g gs)

/-- The OR of a list of formulas. The empty OR is the constant `false`. -/
def bigOr : List (Formula α) → Formula α
  | [] => .const false
  | f :: fs => orCons f fs

/-- The AND of a list of formulas. The empty AND is the constant `true`. -/
def bigAnd : List (Formula α) → Formula α
  | [] => .const true
  | f :: fs => andCons f fs

theorem eval_orCons (x : α → Bool) (f : Formula α) (fs : List (Formula α)) :
    (orCons f fs).eval x = (f :: fs).any fun g => g.eval x := by
  induction fs generalizing f with
  | nil => simp [orCons]
  | cons g gs ih => simp [orCons, ih]

theorem eval_andCons (x : α → Bool) (f : Formula α) (fs : List (Formula α)) :
    (andCons f fs).eval x = (f :: fs).all fun g => g.eval x := by
  induction fs generalizing f with
  | nil => simp [andCons]
  | cons g gs ih => simp [andCons, ih]

@[simp] theorem eval_bigOr (x : α → Bool) (fs : List (Formula α)) :
    (bigOr fs).eval x = fs.any fun g => g.eval x := by
  cases fs with
  | nil => rfl
  | cons f fs => exact eval_orCons x f fs

@[simp] theorem eval_bigAnd (x : α → Bool) (fs : List (Formula α)) :
    (bigAnd fs).eval x = fs.all fun g => g.eval x := by
  cases fs with
  | nil => rfl
  | cons f fs => exact eval_andCons x f fs

theorem leaves_orCons (f : Formula α) (fs : List (Formula α)) :
    (orCons f fs).leaves = ((f :: fs).map leaves).sum := by
  induction fs generalizing f with
  | nil => simp [orCons]
  | cons g gs ih => simp [orCons, ih]

theorem leaves_andCons (f : Formula α) (fs : List (Formula α)) :
    (andCons f fs).leaves = ((f :: fs).map leaves).sum := by
  induction fs generalizing f with
  | nil => simp [andCons]
  | cons g gs ih => simp [andCons, ih]

@[simp] theorem leaves_bigOr (fs : List (Formula α)) : (bigOr fs).leaves = (fs.map leaves).sum := by
  cases fs with
  | nil => rfl
  | cons f fs => exact leaves_orCons f fs

@[simp] theorem leaves_bigAnd (fs : List (Formula α)) :
    (bigAnd fs).leaves = (fs.map leaves).sum := by
  cases fs with
  | nil => rfl
  | cons f fs => exact leaves_andCons f fs

/-! ### Duality -/

/-- The dual formula: AND and OR exchanged, constants negated. -/
@[simp] def dual : Formula α → Formula α
  | var i => .var i
  | const b => .const (!b)
  | and f g => .or (dual f) (dual g)
  | or f g => .and (dual f) (dual g)

/-- The dual formula computes the dual function `x ↦ ¬ f (¬ x)`. -/
theorem eval_dual (x : α → Bool) (f : Formula α) :
    f.dual.eval x = !f.eval fun i => !x i := by
  induction f <;> simp_all

theorem charge_dual {M : Type*} [AddCommMonoid M] (w : α → M) (f : Formula α) :
    f.dual.charge w = f.charge w := by
  induction f <;> simp_all

theorem leaves_dual (f : Formula α) : f.dual.leaves = f.leaves := by
  induction f <;> simp_all

end Formula

end ExplicitMajority
