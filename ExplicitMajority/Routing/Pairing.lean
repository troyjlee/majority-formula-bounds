import ExplicitMajority.Routing.Ordered

/-!
# Paired cancellations at a split pass

Manuscript §7.1, the first refinement, and the paired case of Lemma "Signed induction". At a
paired pass, write `A` and `F` for the clipped signed counts of a main column and of the companion
column on the same label. A signed comparison with signed count `σ` has, at each rank `r ≥ 1`, a
low output `lowBit σ r = [r ≤ σ]` (a low mark is a one) and a high output
`highBit σ r = [−r < σ]` (a high mark is a zero). These are the entries `h = r` and `h = 1 − r` of
the capped comparison `[h ≤ σ]` (`highBit_eq`).

"At each rank, compare the actual low output of the main comparison with the actual high output of
the companion by AND and OR, and do the same in the opposite pairing." A comparator sends a low bit
`x` and a high bit `y` to `x ∧ y` (low) and `x ∨ y` (high).

* `pair_conserves`: each comparator conserves actual ones.
* `pairing_survivors`: over the ranks `1, …, R` with `R ≥ |A|, |F|`, the two pairings leave exactly
  `|A + F|` marks, and `pairing_signed`: the low survivors minus the high survivors are `A + F`.
* `pairing1_low_iff`, `pairing1_high_iff` (pointwise) and `pairing1_low`, `pairing1_high`
  (counts): the survivors of the first pairing occupy the ranks `(F⁻, A⁺]` (low marks) and
  `(A⁺, F⁻]` (high marks), where `x^± = max(±x, 0)`; the second pairing exchanges `A` and `F`.
* `route_pairLow`, `route_pairHigh`: split at the cuts `W ≤ V` of the pass, the forwarded, waiting
  and permanent pieces of the survivors hold the survivors at the intersected ranks.
* `pairing_above_cap`: at a rank above the companion's cap (`|F| ≤ K < r`), the first pairing
  passes the main low output and the second the main high output: only the main ranks survive.
-/

namespace ExplicitMajority

namespace Routing

open Finset

/-- The low output at rank `r ≥ 1` of a signed comparison with signed count `σ`: a low mark (a one)
exactly when `σ ≥ r`. -/
def lowBit (σ : ℤ) (r : ℕ) : Bool := decide ((r : ℤ) ≤ σ)

/-- The high output at rank `r ≥ 1`: a high mark (a zero) exactly when `σ ≤ −r`. -/
def highBit (σ : ℤ) (r : ℕ) : Bool := decide (-(r : ℤ) < σ)

/-- The high output at rank `r` is the capped comparison's entry `h = 1 − r`, `[h ≤ σ]`. -/
theorem highBit_eq (σ : ℤ) (r : ℕ) : highBit σ r = decide (1 - (r : ℤ) ≤ σ) := by
  unfold highBit; rw [decide_eq_decide]; omega

/-- **Each comparator conserves actual ones.** -/
theorem pair_conserves (x y : Bool) : (x && y).toNat + (x || y).toNat = x.toNat + y.toNat := by
  cases x <;> cases y <;> rfl

theorem card_filter_range_Ico (R a b : ℕ) (hb : b ≤ R) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ a ≤ i ∧ i < b) : ((range R).filter p).card = b - a := by
  have : (range R).filter p = Ico a b := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico, hp]
    omega
  rw [this, Nat.card_Ico]

/-- **Pointwise, the low survivors of the first pairing** (main low against companion high): rank
`i + 1` survives as a low mark exactly when `F⁻ ≤ i < A⁺`, i.e. the rank lies in `(F⁻, A⁺]`. -/
theorem pairing1_low_iff (A F : ℤ) (i : ℕ) :
    (lowBit A (i + 1) && highBit F (i + 1)) = true ↔ (-F).toNat ≤ i ∧ i < A.toNat := by
  simp only [lowBit, highBit, Bool.and_eq_true, decide_eq_true_eq]; push_cast; omega

/-- **Pointwise, the high survivors of the first pairing**: rank `i + 1` survives as a high mark
(the high output is `false`) exactly when `A⁺ ≤ i < F⁻`, i.e. the rank lies in `(A⁺, F⁻]`. -/
theorem pairing1_high_iff (A F : ℤ) (i : ℕ) :
    (!(lowBit A (i + 1) || highBit F (i + 1))) = true ↔ A.toNat ≤ i ∧ i < (-F).toNat := by
  simp only [lowBit, highBit, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  push_cast; omega

/-- The low survivors of the first pairing are the ranks `(F⁻, A⁺]`. -/
theorem pairing1_low (A F : ℤ) (R : ℕ) (hA : A.natAbs ≤ R) :
    ((range R).filter fun i => (lowBit A (i + 1) && highBit F (i + 1)) = true).card =
      A.toNat - (-F).toNat :=
  card_filter_range_Ico R _ _ (by omega) _ fun i => by
    simp only [lowBit, highBit, Bool.and_eq_true, decide_eq_true_eq]; push_cast; omega

/-- The high survivors of the first pairing are the ranks `(A⁺, F⁻]`. -/
theorem pairing1_high (A F : ℤ) (R : ℕ) (hF : F.natAbs ≤ R) :
    ((range R).filter fun i => (!(lowBit A (i + 1) || highBit F (i + 1))) = true).card =
      (-F).toNat - A.toNat :=
  card_filter_range_Ico R _ _ (by omega) _ fun i => by
    simp only [lowBit, highBit, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    push_cast; omega

/-- **Paired cancellations** (§7.1): over the ranks `1, …, R` with `R ≥ |A|, |F|`, the first pairing
(main low against companion high) and the second (companion low against main high) leave exactly
`|A + F|` marks. -/
theorem pairing_survivors (A F : ℤ) (R : ℕ) (hA : A.natAbs ≤ R) (hF : F.natAbs ≤ R) :
    ((range R).filter fun i => (lowBit A (i + 1) && highBit F (i + 1)) = true).card +
      ((range R).filter fun i => (!(lowBit A (i + 1) || highBit F (i + 1))) = true).card +
      (((range R).filter fun i => (lowBit F (i + 1) && highBit A (i + 1)) = true).card +
        ((range R).filter fun i => (!(lowBit F (i + 1) || highBit A (i + 1))) = true).card) =
      (A + F).natAbs := by
  rw [pairing1_low A F R hA, pairing1_high A F R hF, pairing1_low F A R hF,
    pairing1_high F A R hA]
  omega

/-- The survivors carry the signed difference: low survivors minus high survivors is `A + F`. -/
theorem pairing_signed (A F : ℤ) (R : ℕ) (hA : A.natAbs ≤ R) (hF : F.natAbs ≤ R) :
    (((range R).filter fun i => (lowBit A (i + 1) && highBit F (i + 1)) = true).card : ℤ) -
      ((range R).filter fun i => (!(lowBit A (i + 1) || highBit F (i + 1))) = true).card +
      (((range R).filter fun i => (lowBit F (i + 1) && highBit A (i + 1)) = true).card -
        ((range R).filter fun i => (!(lowBit F (i + 1) || highBit A (i + 1))) = true).card) =
      A + F := by
  rw [pairing1_low A F R hA, pairing1_high A F R hF, pairing1_low F A R hF,
    pairing1_high F A R hA]
  omega

/-- The low survivor marks of the first pairing, listed by rank `1, …, R`. -/
def pairLowMarks (A F : ℤ) (R : ℕ) : List Bool :=
  (List.range R).map fun i => lowBit A (i + 1) && highBit F (i + 1)

/-- The high survivor marks of the first pairing (`true` where the high output is a mark). -/
def pairHighMarks (A F : ℤ) (R : ℕ) : List Bool :=
  (List.range R).map fun i => !(lowBit A (i + 1) || highBit F (i + 1))

theorem pairLowMarks_eq (A F : ℤ) (R : ℕ) :
    pairLowMarks A F R = intervalList (-F).toNat A.toNat R := by
  unfold pairLowMarks intervalList
  refine List.map_congr_left fun i _ => ?_
  rw [Bool.eq_iff_iff, pairing1_low_iff, decide_eq_true_iff]

theorem pairHighMarks_eq (A F : ℤ) (R : ℕ) :
    pairHighMarks A F R = intervalList A.toNat (-F).toNat R := by
  unfold pairHighMarks intervalList
  refine List.map_congr_left fun i _ => ?_
  rw [Bool.eq_iff_iff, pairing1_high_iff, decide_eq_true_iff]

/-- **Routing the survivors of a paired comparison** (§7.1): split at the cuts `W ≤ V`, the
forwarded, waiting and permanent pieces of the first pairing's low survivors hold the survivors at
the positions `[F⁻, A⁺) ∩ [0, W)`, `∩ [W, V)` and `∩ [V, R)`. -/
theorem route_pairLow {W V : ℕ} (h : W ≤ V) (A F : ℤ) (R : ℕ) :
    (forwardPart W (pairLowMarks A F R)).count true = min A.toNat (min W R) - (-F).toNat ∧
      (waitPart W V (pairLowMarks A F R)).count true =
        (min A.toNat (min V R) - (-F).toNat) - (min A.toNat (min W R) - (-F).toNat) ∧
      (permPart V (pairLowMarks A F R)).count true =
        (min A.toNat R - (-F).toNat) - (min A.toNat (min V R) - (-F).toNat) := by
  rw [pairLowMarks_eq]
  exact route_intervalList h _ _ R

/-- The same for the first pairing's high survivors, at the positions `[A⁺, F⁻)`. -/
theorem route_pairHigh {W V : ℕ} (h : W ≤ V) (A F : ℤ) (R : ℕ) :
    (forwardPart W (pairHighMarks A F R)).count true = min (-F).toNat (min W R) - A.toNat ∧
      (waitPart W V (pairHighMarks A F R)).count true =
        (min (-F).toNat (min V R) - A.toNat) - (min (-F).toNat (min W R) - A.toNat) ∧
      (permPart V (pairHighMarks A F R)).count true =
        (min (-F).toNat R - A.toNat) - (min (-F).toNat (min V R) - A.toNat) := by
  rw [pairHighMarks_eq]
  exact route_intervalList h _ _ R

/-- **Above the companion's cap only the main ranks survive**: if `|F| ≤ K < r`, the first pairing
outputs the main low bit and no high mark, and the second outputs no low mark and the main high
bit. -/
theorem pairing_above_cap (A F : ℤ) {K r : ℕ} (hF : F.natAbs ≤ K) (hr : K < r) :
    (lowBit A r && highBit F r) = lowBit A r ∧ (lowBit A r || highBit F r) = true ∧
      (lowBit F r && highBit A r) = false ∧ (lowBit F r || highBit A r) = highBit A r := by
  have h1 : highBit F r = true := by
    simp only [highBit, decide_eq_true_eq]; omega
  have h2 : lowBit F r = false := by
    simp only [lowBit, decide_eq_false_iff_not]; omega
  simp [h1, h2]

end Routing

end ExplicitMajority
