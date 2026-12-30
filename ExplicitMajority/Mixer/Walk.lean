import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bits

/-!
# Nonbacktracking walks and the row permutations

Manuscript, §3.3, proof of Lemma 6 (Row mixer). The columns `Fin w` are both sides of a cubic
bipartite multigraph whose edges are colored by three perfect matchings: color `c` joins left
vertex `j` to right vertex `σ c j`, for three permutations `σ : Fin 3 → Equiv.Perm (Fin w)`
(parallel edges are allowed; they carry different colors).

A row index `i` with `s` binary digits chooses a walk: start with the virtual previous color `0`;
for each digit `e`, from the most to the least significant, take the edge of color `c + 1 + e`
(mod 3), where `c` is the previous color (`nextColor`). Successive colors differ, so the walk
never immediately reverses an edge, and the two possible next colors are exactly the two colors
other than `c` (`nextColor_ne`, `exists_nextColor`). The walk moves column labels from the side it
starts on to the side it ends on; `walkL sd c n i` is that map, on labels, for the low `n` digits
of `i`, starting on side `sd` (`false` = left) after color `c`. The row permutation is
`rowPerm σ s i = walkL σ false 0 s i`.

* A walk reads only the digits it uses (`walkL_congr`).
* **Prefix and suffix** (`walkL_add`, `rowPerm_factor`): the rows of an aligned block of `2^t`
  rows share their high digits `a`; their permutations all start with the prefix walk
  `rowPerm σ n a` and continue with a suffix walk `suffixPerm σ n c t b` that depends only on the
  low digits `b` and on the prefix's last color `c = lastColor 0 n a`.
* **The inverse-walk factorization** (`rowPerm_symm_factor`), used in §9.2: the inverse
  permutation of the row word `αβ` is `Π_α ∘ Π'_{β, s(α)}`, with `Π_α` the inverse prefix walk and
  `Π'` the inverse suffix walk, which depends on `α` only through its last color `s(α) : Fin 3`,
  one of three states.
-/

namespace ExplicitMajority

namespace Mixer

/-- The color after `c` chosen by the binary digit `e`: `c + 1` for `e = false` and `c + 2` for
`e = true` (mod 3). -/
def nextColor (c : Fin 3) (e : Bool) : Fin 3 := c + 1 + (if e then 1 else 0)

theorem nextColor_ne (c : Fin 3) (e : Bool) : nextColor c e ≠ c := by
  revert c e; decide

/-- The two digits give the two colors other than `c`. -/
theorem exists_nextColor {c c' : Fin 3} (h : c' ≠ c) : ∃ e, nextColor c e = c' := by
  revert c c' h; decide

theorem nextColor_injective (c : Fin 3) : Function.Injective (nextColor c) := by
  intro e e'; revert c e e'; decide

variable {w : ℕ} (σ : Fin 3 → Equiv.Perm (Fin w))

/-- One step along color `c` on column labels, from side `sd`: from the left (`sd = false`) by
`σ c`, from the right by its inverse. -/
def stepL (sd : Bool) (c : Fin 3) : Equiv.Perm (Fin w) := if sd then (σ c).symm else σ c

/-- The walk that reads the binary digits `n - 1, …, 0` of `i` (most significant first),
starting on side `sd` after color `c`, as a map of column labels. -/
def walkL : Bool → Fin 3 → ℕ → ℕ → Equiv.Perm (Fin w)
  | _, _, 0, _ => 1
  | sd, c, n + 1, i =>
      (stepL σ sd (nextColor c (i.testBit n))).trans
        (walkL (!sd) (nextColor c (i.testBit n)) n i)

/-- The color of the last edge after reading the digits `n - 1, …, 0` of `i` after color `c`
(`c` itself when `n = 0`). -/
def lastColor : Fin 3 → ℕ → ℕ → Fin 3
  | c, 0, _ => c
  | c, n + 1, i => lastColor (nextColor c (i.testBit n)) n i

/-- **The row permutation** of row `i` of a band whose rows are written with `s` binary digits:
the walk from the left side after the virtual color `0`. -/
def rowPerm (s i : ℕ) : Equiv.Perm (Fin w) := walkL σ false 0 s i

/-- The suffix walk of an aligned node: `t` digits of `b`, read on the side reached after a
prefix of `n` steps, after the prefix's last color `c`. -/
def suffixPerm (n : ℕ) (c : Fin 3) (t b : ℕ) : Equiv.Perm (Fin w) := walkL σ n.bodd c t b

@[simp] theorem walkL_zero (sd : Bool) (c : Fin 3) (i : ℕ) : walkL σ sd c 0 i = 1 := rfl

theorem walkL_succ (sd : Bool) (c : Fin 3) (n i : ℕ) :
    walkL σ sd c (n + 1) i =
      (stepL σ sd (nextColor c (i.testBit n))).trans
        (walkL σ (!sd) (nextColor c (i.testBit n)) n i) := rfl

/-- A walk of `n` steps reads only the digits below `n`. -/
theorem walkL_congr {n i i' : ℕ} (h : ∀ k < n, i.testBit k = i'.testBit k) (sd : Bool)
    (c : Fin 3) : walkL σ sd c n i = walkL σ sd c n i' := by
  induction n generalizing sd c with
  | zero => rfl
  | succ n ih =>
    rw [walkL_succ, walkL_succ, h n (Nat.lt_succ_self n),
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

theorem lastColor_congr {n i i' : ℕ} (h : ∀ k < n, i.testBit k = i'.testBit k) (c : Fin 3) :
    lastColor c n i = lastColor c n i' := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [lastColor]
    rw [h n (Nat.lt_succ_self n), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- **Prefix and suffix.** The walk on the digits of `i` below `n + t` is the walk on the high
digits (those of `i / 2^t`) followed by the walk on the low `t` digits, which starts on the side
reached after `n` steps and after the last color of the prefix. -/
theorem walkL_add (sd : Bool) (c : Fin 3) (n t i : ℕ) :
    walkL σ sd c (n + t) i =
      (walkL σ sd c n (i / 2 ^ t)).trans
        (walkL σ (sd ^^ n.bodd) (lastColor c n (i / 2 ^ t)) t i) := by
  induction n generalizing sd c with
  | zero =>
    simp only [Nat.zero_add, walkL_zero, Nat.bodd_zero, Bool.xor_false, lastColor]
    rfl
  | succ n ih =>
    have h1 : n + 1 + t = (n + t) + 1 := by omega
    have h2 : (sd ^^ (n + 1).bodd) = (!sd ^^ n.bodd) := by cases sd <;> simp [Nat.bodd_succ]
    rw [h1, walkL_succ, walkL_succ, ih, Nat.testBit_div_two_pow, Equiv.trans_assoc, h2]
    simp only [lastColor, Nat.testBit_div_two_pow]

theorem lastColor_add (c : Fin 3) (n t i : ℕ) :
    lastColor c (n + t) i = lastColor (lastColor c n (i / 2 ^ t)) t i := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [lastColor]
    rw [ih, Nat.testBit_div_two_pow]

theorem div_two_pow_eq {t a b : ℕ} (hb : b < 2 ^ t) : (a * 2 ^ t + b) / 2 ^ t = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt hb,
    Nat.zero_add]

theorem testBit_low {t a b : ℕ} (hb : b < 2 ^ t) {k : ℕ} (hk : k < t) :
    (a * 2 ^ t + b).testBit k = b.testBit k := by
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add a hb]
  simp [hk]

/-- **The rows of an aligned node share a prefix.** Row `a 2^t + b` (`b < 2^t`) of a band with
`n + t` digits is the prefix walk of `a` followed by the suffix walk of `b` after the prefix's
last color. -/
theorem rowPerm_factor (n t a b : ℕ) (hb : b < 2 ^ t) :
    rowPerm σ (n + t) (a * 2 ^ t + b) =
      (rowPerm σ n a).trans (suffixPerm σ n (lastColor 0 n a) t b) := by
  rw [rowPerm, walkL_add, div_two_pow_eq hb]
  simp only [rowPerm, suffixPerm, Bool.false_xor]
  congr 1
  exact walkL_congr σ (fun k hk => testBit_low hb hk) _ _

/-- **The inverse-walk factorization** `P_{αβ}^{-1} = Π_α ∘ Π'_{β, s(α)}`: the inverse
permutation of row `a 2^t + b` first undoes the suffix walk, which depends on the prefix `a` only
through its last color `lastColor 0 n a : Fin 3` (three possible states), and then undoes the
prefix walk, which depends only on `a`. -/
theorem rowPerm_symm_factor (n t a b : ℕ) (hb : b < 2 ^ t) :
    (rowPerm σ (n + t) (a * 2 ^ t + b)).symm =
      (suffixPerm σ n (lastColor 0 n a) t b).symm.trans (rowPerm σ n a).symm := by
  rw [rowPerm_factor σ n t a b hb]; rfl

end Mixer

end ExplicitMajority
