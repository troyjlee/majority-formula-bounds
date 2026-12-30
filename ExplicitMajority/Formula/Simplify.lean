import ExplicitMajority.Formula.Basic

/-!
# Constant simplification

`simplify` propagates constants bottom-up: `false ∧ g = false`, `true ∧ g = g`, and dually for
OR. The result computes the same function (`eval_simplify`), has no more weighted leaves
(`charge_simplify_le`, `leaves_simplify_le`) and is `Normal`: a single constant, or a formula
without constant leaves (`normal_simplify`). A normal formula with `s` variable leaves has at
most `2 s + 1` nodes (`size_le_of_normal`); this is what bounds the length of a serialized
output tree by its number of variable leaves.
-/

namespace ExplicitMajority

namespace Formula

variable {α : Type*}

/-- The value of a constant leaf; `none` for every other formula. -/
def constVal? : Formula α → Option Bool
  | const b => some b
  | _ => none

theorem constVal?_eq_some {f : Formula α} {b : Bool} : f.constVal? = some b ↔ f = const b := by
  cases f <;> simp [constVal?]

/-- AND with constant folding. -/
def mkAnd (f g : Formula α) : Formula α :=
  match f.constVal?, g.constVal? with
  | some false, _ => const false
  | some true, _ => g
  | none, some false => const false
  | none, some true => f
  | none, none => and f g

/-- OR with constant folding. -/
def mkOr (f g : Formula α) : Formula α :=
  match f.constVal?, g.constVal? with
  | some true, _ => const true
  | some false, _ => g
  | none, some true => const true
  | none, some false => f
  | none, none => or f g

theorem eval_mkAnd (x : α → Bool) (f g : Formula α) :
    (mkAnd f g).eval x = (f.eval x && g.eval x) := by
  unfold mkAnd
  split <;> simp_all [constVal?_eq_some]

theorem eval_mkOr (x : α → Bool) (f g : Formula α) :
    (mkOr f g).eval x = (f.eval x || g.eval x) := by
  unfold mkOr
  split <;> simp_all [constVal?_eq_some]

theorem charge_mkAnd_le (w : α → ℕ) (f g : Formula α) :
    (mkAnd f g).charge w ≤ f.charge w + g.charge w := by
  unfold mkAnd
  split <;> simp_all [constVal?_eq_some]

theorem charge_mkOr_le (w : α → ℕ) (f g : Formula α) :
    (mkOr f g).charge w ≤ f.charge w + g.charge w := by
  unfold mkOr
  split <;> simp_all [constVal?_eq_some]

/-- Constant propagation, bottom-up. -/
def simplify : Formula α → Formula α
  | var i => var i
  | const b => const b
  | and f g => mkAnd (simplify f) (simplify g)
  | or f g => mkOr (simplify f) (simplify g)

@[simp] theorem eval_simplify (x : α → Bool) (f : Formula α) : f.simplify.eval x = f.eval x := by
  induction f <;> simp_all [simplify, eval_mkAnd, eval_mkOr]

theorem charge_simplify_le (w : α → ℕ) (f : Formula α) : f.simplify.charge w ≤ f.charge w := by
  induction f with
  | var i => exact Nat.le_refl _
  | const b => exact Nat.le_refl _
  | and f g ihf ihg => exact Nat.le_trans (charge_mkAnd_le w _ _) (Nat.add_le_add ihf ihg)
  | or f g ihf ihg => exact Nat.le_trans (charge_mkOr_le w _ _) (Nat.add_le_add ihf ihg)

theorem leaves_simplify_le (f : Formula α) : f.simplify.leaves ≤ f.leaves := by
  rw [leaves_eq_charge, leaves_eq_charge]
  exact charge_simplify_le _ f

/-! ### Normal formulas -/

/-- `f` has no constant leaf. -/
def ConstFree : Formula α → Prop
  | var _ => True
  | const _ => False
  | and f g => ConstFree f ∧ ConstFree g
  | or f g => ConstFree f ∧ ConstFree g

/-- A formula is normal if it is a single constant or has no constant leaf. -/
def Normal (f : Formula α) : Prop := (∃ b, f = const b) ∨ ConstFree f

theorem Normal.constFree {f : Formula α} (hf : Normal f) (h : f.constVal? = none) :
    ConstFree f := by
  rcases hf with ⟨b, rfl⟩ | hf
  · simp [constVal?] at h
  · exact hf

theorem normal_mkAnd {f g : Formula α} (hf : Normal f) (hg : Normal g) : Normal (mkAnd f g) := by
  unfold mkAnd
  split
  · exact .inl ⟨false, rfl⟩
  · exact hg
  · exact .inl ⟨false, rfl⟩
  · exact hf
  · rename_i h₁ h₂
    exact .inr ⟨hf.constFree h₁, hg.constFree h₂⟩

theorem normal_mkOr {f g : Formula α} (hf : Normal f) (hg : Normal g) : Normal (mkOr f g) := by
  unfold mkOr
  split
  · exact .inl ⟨true, rfl⟩
  · exact hg
  · exact .inl ⟨true, rfl⟩
  · exact hf
  · rename_i h₁ h₂
    exact .inr ⟨hf.constFree h₁, hg.constFree h₂⟩

theorem normal_simplify (f : Formula α) : Normal f.simplify := by
  induction f with
  | var i => exact .inr trivial
  | const b => exact .inl ⟨b, rfl⟩
  | and f g ihf ihg => exact normal_mkAnd ihf ihg
  | or f g ihf ihg => exact normal_mkOr ihf ihg

/-- The number of nodes: variable leaves, constant leaves and gates. -/
@[simp] def size : Formula α → ℕ
  | var _ => 1
  | const _ => 1
  | and f g => size f + size g + 1
  | or f g => size f + size g + 1

theorem size_add_one_of_constFree {f : Formula α} (h : ConstFree f) :
    f.size + 1 = 2 * f.leaves := by
  induction f with
  | var i => rfl
  | const b => exact False.elim h
  | and f g ihf ihg =>
    obtain ⟨hf, hg⟩ := h
    have := ihf hf
    have := ihg hg
    simp only [size, leaves]
    omega
  | or f g ihf ihg =>
    obtain ⟨hf, hg⟩ := h
    have := ihf hf
    have := ihg hg
    simp only [size, leaves]
    omega

/-- A normal formula with `s` variable leaves has at most `2 s + 1` nodes. -/
theorem size_le_of_normal {f : Formula α} (h : Normal f) : f.size ≤ 2 * f.leaves + 1 := by
  rcases h with ⟨b, rfl⟩ | h
  · simp
  · have := size_add_one_of_constFree h
    omega

end Formula

end ExplicitMajority
