import ExplicitMajority.Routing.Caps
import ExplicitMajority.Routing.Estimates
import ExplicitMajority.Routing.Pairing

/-!
# One pass at the column level (§7.1, §7.3)

At pass `i` each column (a baseline and a lane) has, on each sign, the raw marks of all its
sources: `u` low marks and `w` high marks for the main comparison, `uF` and `wF` for the companion
at a paired pass (both zero at an unpaired pass). Part 1 gives the exact operations:
- **caps** (`Routing/Caps.lean`): when every private cap is at least the common cap `L ≥ 1`, the
  final comparison sees `min(raw, L)` (`count_sharedPass`), and all other marks are permanent
  (`count_shared_conserve`); `shared_excess` below restates this as: the permanent lists hold
  exactly `raw − min(raw, L)` marks. So the main column's **clipped signed count** is
  `A = min(u, L) − min(w, L)` (`clipSigned`) and its **unsigned excess** is
  `(u − L)^+ + (w − L)^+` (`capExcess`); the companion has `F` and its excess with its cap `K`.
- **pairings** (`Routing/Pairing.lean`): the survivors of the two pairings are the ranks
  `(F⁻, A⁺]`, `(A⁺, F⁻]` (first pairing; low, high) and `(A⁻, F⁺]`, `(F⁺, A⁻]` (second pairing).
  With `F = 0` these are the ranks `1, …, |A|` of the signed comparison.
- **routing by rank** (`Routing/Ordered.lean`): ranks through `W` go forward, `(W, V]` wait, the
  rest are permanent.

`survAbove A F z` counts the survivors at ranks above `z` (`survAbove_eq`: the actual comparator
outputs), `sSurvAbove` the low minus the high ones; `route_survivors` identifies the forwarded,
waiting and permanent pieces of part 1's routing with differences of `survAbove`.

The estimates (§7.3, proof of Lemma "Signed induction"), for reference values `μ` of the four raw
counts (in use, the raw means) with `σ` the sum of the four squared deviations `Σ_c (y_c − μ)²`
(`sqDev`):
* `pass_survivors_le`: if the caps are above the references (clipping then fixes them and is
  1-Lipschitz), the survivors number at most `2 √(N σ) + N |μ_A + μ_F|`, where
  `μ_A = μ_u − μ_w`, `μ_F = μ_{uF} − μ_{wF}`; with the raw means `N(μ_A + μ_F)` is the arriving
  signed total (`mean_signed_eq`).
* `pass_tail_le`: the survivors beyond rank `z > 0`, with `z ≥ 2|μ_A|, 2|μ_F|`, number at most
  `σ / z`.
* `pass_excess_le`: if the caps are above twice the references, the unsigned excess is at most
  `σ_main/(2L) + σ_comp/(2K)`.
* `pass_signed_eq`: signed survivors plus signed excess equal the arriving signed total
  (conservation of actual ones).
* `pass_band_le`: for a band of ranks `[z, 2z)`, `z · (marks in the band) ≤ 2σ + (z₀ + 1) Σ survivors`
  whenever `z₀ > 0` and `z₀ ≥ 2|μ_A|, 2|μ_F|` (for (eq:band)).

The special sources (§7.3): sliced to a band of ranks `(lo, hi]`, each survivor family `(y, x]` is
the interval `[f(min x y), f x)` of band positions, `f t = sliceMarks t lo hi` ("a difference of two
prefixes"), holding exactly the family's survivors in the band (`family_interval`). Against
reference families, each family's two endpoints deviate by at most `2|x − x'| + |y − y'|`
(`familyDev_le`), so the four families together by at most `3(|A − a₀| + |F − f₀|)` (`bandDev`,
`bandDev_le`). `Passes.special_dev_le` (`Routing/Induction.lean`) compares this with `dev`.
-/

namespace ExplicitMajority

namespace Routing

open Finset

/-! ### Survivors by rank -/

/-- The survivors at ranks above `z` of the two pairings of a main column (clipped signed count
`A`) with a companion column (clipped signed count `F`): the ranks `(F⁻, A⁺]` and `(A⁺, F⁻]` of the
first pairing and `(A⁻, F⁺]`, `(F⁺, A⁻]` of the second, beyond `z`. With `F = 0` these are the ranks
`z + 1, …, |A|` of the signed comparison. -/
def survAbove (A F : ℤ) (z : ℕ) : ℕ :=
  (A.toNat - max (-F).toNat z) + ((-F).toNat - max A.toNat z) +
    (F.toNat - max (-A).toNat z) + ((-A).toNat - max F.toNat z)

/-- The low survivors minus the high survivors at ranks above `z`. -/
def sSurvAbove (A F : ℤ) (z : ℕ) : ℤ :=
  ((A.toNat - max (-F).toNat z : ℕ) : ℤ) - ((-F).toNat - max A.toNat z : ℕ) +
    ((F.toNat - max (-A).toNat z : ℕ) : ℤ) - ((-A).toNat - max F.toNat z : ℕ)

/-- **`survAbove` counts the actual comparator outputs**: over the ranks `i + 1 ≤ R` with
`R ≥ |A|, |F|`, the marks at ranks above `z` of the four survivor lists of the two pairings
(`Routing/Pairing.lean`). -/
theorem survAbove_eq (A F : ℤ) (z R : ℕ) (hA : A.natAbs ≤ R) (hF : F.natAbs ≤ R) :
    survAbove A F z =
      ((range R).filter fun i => z ≤ i ∧ (lowBit A (i + 1) && highBit F (i + 1)) = true).card +
      ((range R).filter fun i => z ≤ i ∧ (!(lowBit A (i + 1) || highBit F (i + 1))) = true).card +
      ((range R).filter fun i => z ≤ i ∧ (lowBit F (i + 1) && highBit A (i + 1)) = true).card +
      ((range R).filter fun i => z ≤ i ∧ (!(lowBit F (i + 1) || highBit A (i + 1))) = true).card := by
  rw [card_filter_range_Ico R (max (-F).toNat z) A.toNat (by omega) _ fun i => by
      rw [pairing1_low_iff]; omega,
    card_filter_range_Ico R (max A.toNat z) (-F).toNat (by omega) _ fun i => by
      rw [pairing1_high_iff]; omega,
    card_filter_range_Ico R (max (-A).toNat z) F.toNat (by omega) _ fun i => by
      rw [pairing1_low_iff]; omega,
    card_filter_range_Ico R (max F.toNat z) (-A).toNat (by omega) _ fun i => by
      rw [pairing1_high_iff]; omega]
  unfold survAbove
  omega

/-- All survivors: `survAbove A F 0 = |A + F|` (`pairing_survivors`). -/
theorem survAbove_zero (A F : ℤ) : survAbove A F 0 = (A + F).natAbs := by
  unfold survAbove; omega

/-- The signed survivors: `sSurvAbove A F 0 = A + F` (`pairing_signed`). -/
theorem sSurvAbove_zero (A F : ℤ) : sSurvAbove A F 0 = A + F := by
  unfold sSurvAbove; omega

theorem survAbove_anti (A F : ℤ) {z z' : ℕ} (h : z ≤ z') : survAbove A F z' ≤ survAbove A F z := by
  unfold survAbove; omega

/-- Survivors beyond `z` come from ranks beyond `z` of the main or of the companion column. -/
theorem survAbove_le (A F : ℤ) (z : ℕ) :
    survAbove A F z ≤ (A.natAbs - z) + (F.natAbs - z) := by
  unfold survAbove; omega

theorem abs_four_signed_le (a b c d : ℕ) : |(a : ℤ) - b + c - d| ≤ ((a + b + c + d : ℕ) : ℤ) := by
  rw [abs_le]; push_cast; omega

theorem abs_four_signed_piece_le {a b c d a' b' c' d' : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c)
    (hd : d' ≤ d) :
    |((a : ℤ) - b + c - d) - ((a' : ℤ) - b' + c' - d')| ≤
      ((a + b + c + d - (a' + b' + c' + d') : ℕ) : ℤ) := by
  rw [abs_le]; omega

/-- A piece of ranks `(z, z']` holds at least as many survivors as the absolute value of its
signed survivors. -/
theorem abs_sSurv_piece_le (A F : ℤ) {z z' : ℕ} (h : z ≤ z') :
    |sSurvAbove A F z - sSurvAbove A F z'| ≤ ((survAbove A F z - survAbove A F z' : ℕ) : ℤ) := by
  unfold sSurvAbove survAbove
  exact abs_four_signed_piece_le (by omega) (by omega) (by omega) (by omega)

theorem abs_sSurvAbove_le (A F : ℤ) (z : ℕ) : |sSurvAbove A F z| ≤ (survAbove A F z : ℤ) := by
  unfold sSurvAbove survAbove
  exact abs_four_signed_le _ _ _ _

/-- One survivor family `(f, a]` of ranks (`a ≤ R`), routed at `W ≤ V`: the counts of part 1's
pieces as differences of the marks beyond `0`, `W` and `V`. -/
theorem route_piece {R : ℕ} (a f : ℕ) (ha : a ≤ R) {W V : ℕ} (hWV : W ≤ V) :
    min a (min W R) - f = (a - max f 0) - (a - max f W) ∧
      (min a (min V R) - f) - (min a (min W R) - f) = (a - max f W) - (a - max f V) ∧
      (min a R - f) - (min a (min V R) - f) = a - max f V ∧
      a - max f W ≤ a - max f 0 ∧ a - max f V ≤ a - max f W := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sum4_sub {x0 xW y0 yW z0 zW t0 tW : ℕ} (hx : xW ≤ x0) (hy : yW ≤ y0) (hz : zW ≤ z0)
    (ht : tW ≤ t0) :
    (x0 - xW) + (y0 - yW) + (z0 - zW) + (t0 - tW) = (x0 + y0 + z0 + t0) - (xW + yW + zW + tW) := by
  omega

/-- **Routing the survivors** (part 1's `forwardPart`, `waitPart`, `permPart` on the four survivor
lists of the two pairings): for `W ≤ V` and `R ≥ |A|, |F|`, the forwarded marks are
`survAbove A F 0 − survAbove A F W`, the waiting ones `survAbove A F W − survAbove A F V`, and the
permanent ones `survAbove A F V`. -/
theorem route_survivors {W V : ℕ} (hWV : W ≤ V) (A F : ℤ) (R : ℕ) (hA : A.natAbs ≤ R)
    (hF : F.natAbs ≤ R) :
    (forwardPart W (pairLowMarks A F R)).count true +
        (forwardPart W (pairHighMarks A F R)).count true +
        (forwardPart W (pairLowMarks F A R)).count true +
        (forwardPart W (pairHighMarks F A R)).count true =
      survAbove A F 0 - survAbove A F W ∧
    (waitPart W V (pairLowMarks A F R)).count true + (waitPart W V (pairHighMarks A F R)).count true +
        (waitPart W V (pairLowMarks F A R)).count true +
        (waitPart W V (pairHighMarks F A R)).count true =
      survAbove A F W - survAbove A F V ∧
    (permPart V (pairLowMarks A F R)).count true + (permPart V (pairHighMarks A F R)).count true +
        (permPart V (pairLowMarks F A R)).count true +
        (permPart V (pairHighMarks F A R)).count true =
      survAbove A F V := by
  have ha1 : A.toNat ≤ R := by omega
  have ha2 : (-A).toNat ≤ R := by omega
  have hf1 : F.toNat ≤ R := by omega
  have hf2 : (-F).toNat ≤ R := by omega
  obtain ⟨p1, p2, p3, p4, p5⟩ := route_piece A.toNat (-F).toNat ha1 hWV
  obtain ⟨q1, q2, q3, q4, q5⟩ := route_piece (-F).toNat A.toNat hf2 hWV
  obtain ⟨r1, r2, r3, r4, r5⟩ := route_piece F.toNat (-A).toNat hf1 hWV
  obtain ⟨s1, s2, s3, s4, s5⟩ := route_piece (-A).toNat F.toNat ha2 hWV
  obtain ⟨l1, l2, l3⟩ := route_pairLow hWV A F R
  obtain ⟨h1, h2, h3⟩ := route_pairHigh hWV A F R
  obtain ⟨k1, k2, k3⟩ := route_pairLow hWV F A R
  obtain ⟨g1, g2, g3⟩ := route_pairHigh hWV F A R
  rw [l1, l2, l3, h1, h2, h3, k1, k2, k3, g1, g2, g3]
  have e0 : survAbove A F 0 = (A.toNat - max (-F).toNat 0) + ((-F).toNat - max A.toNat 0) +
      (F.toNat - max (-A).toNat 0) + ((-A).toNat - max F.toNat 0) := rfl
  have eW : survAbove A F W = (A.toNat - max (-F).toNat W) + ((-F).toNat - max A.toNat W) +
      (F.toNat - max (-A).toNat W) + ((-A).toNat - max F.toNat W) := rfl
  have eV : survAbove A F V = (A.toNat - max (-F).toNat V) + ((-F).toNat - max A.toNat V) +
      (F.toNat - max (-A).toNat V) + ((-A).toNat - max F.toNat V) := rfl
  rw [p3, p2, p1, q3, q2, q1, r3, r2, r1, s3, s2, s1, e0, eW, eV]
  exact ⟨sum4_sub p4 q4 r4 s4, sum4_sub p5 q5 r5 s5, rfl⟩

/-! ### The survivors in a band, as intervals (special sources) -/

/-- The endpoint deviations of one survivor family `(y, x]` of ranks, sliced to the band of ranks
`(lo, hi]`, from a reference family `(y', x']`: in band positions the family is the interval
`[f(min x y), f x)`, `f t = sliceMarks t lo hi` the number of band ranks `≤ t` (§7.3, "a difference
of two prefixes, of lengths `f((A')^+)` and `f(min((A')^+, (F')^-))`"). -/
def familyDev (lo hi x y x' y' : ℕ) : ℕ :=
  ((sliceMarks x lo hi : ℤ) - sliceMarks x' lo hi).natAbs +
    ((sliceMarks (min x y) lo hi : ℤ) - sliceMarks (min x' y') lo hi).natAbs

/-- The endpoint deviations of the four survivor families of the two pairings (`(F⁻, A⁺]`,
`(A⁺, F⁻]`, `(A⁻, F⁺]`, `(F⁺, A⁻]`), sliced to the band `(lo, hi]`, from the families of the
reference counts `a₀`, `f₀`. -/
def bandDev (lo hi : ℕ) (A F a₀ f₀ : ℤ) : ℕ :=
  familyDev lo hi A.toNat (-F).toNat a₀.toNat (-f₀).toNat +
    familyDev lo hi (-F).toNat A.toNat (-f₀).toNat a₀.toNat +
    familyDev lo hi F.toNat (-A).toNat f₀.toNat (-a₀).toNat +
    familyDev lo hi (-A).toNat F.toNat (-a₀).toNat f₀.toNat

/-- The band positions of a family form a valid interval, and it holds exactly the family's
survivors in the band: for `lo ≤ hi`, `f(min x y) ≤ f x` and
`f x − f(min x y) = (x − max(y, lo)) − (x − max(y, hi))`, the difference of `survAbove`'s term at
`lo` and at `hi`. -/
theorem family_interval (lo hi x y : ℕ) (h : lo ≤ hi) :
    sliceMarks (min x y) lo hi ≤ sliceMarks x lo hi ∧
      sliceMarks x lo hi - sliceMarks (min x y) lo hi = (x - max y lo) - (x - max y hi) := by
  unfold sliceMarks
  constructor <;> omega

theorem slice_natAbs_le (a a' lo hi : ℕ) :
    ((sliceMarks a lo hi : ℤ) - sliceMarks a' lo hi).natAbs ≤ ((a : ℤ) - a').natAbs := by
  unfold sliceMarks; omega

theorem familyDev_le (lo hi x y x' y' : ℕ) :
    familyDev lo hi x y x' y' ≤ 2 * ((x : ℤ) - x').natAbs + ((y : ℤ) - y').natAbs := by
  have h1 := slice_natAbs_le x x' lo hi
  have h2 := slice_natAbs_le (min x y) (min x' y') lo hi
  have h3 : (((min x y : ℕ) : ℤ) - (min x' y' : ℕ)).natAbs ≤
      ((x : ℤ) - x').natAbs + ((y : ℤ) - y').natAbs := by omega
  unfold familyDev
  omega

theorem toNat_natAbs_add (A a : ℤ) :
    ((A.toNat : ℤ) - a.toNat).natAbs + (((-A).toNat : ℤ) - (-a).toNat).natAbs = (A - a).natAbs := by
  omega

/-- **The endpoints of the special sources** (§7.3): for every band, the endpoint deviations of the
four survivor families from the reference families are at most `3(|A − a₀| + |F − f₀|)`. -/
theorem bandDev_le (lo hi : ℕ) (A F a₀ f₀ : ℤ) :
    bandDev lo hi A F a₀ f₀ ≤ 3 * ((A - a₀).natAbs + (F - f₀).natAbs) := by
  have e1 := familyDev_le lo hi A.toNat (-F).toNat a₀.toNat (-f₀).toNat
  have e2 := familyDev_le lo hi (-F).toNat A.toNat (-f₀).toNat a₀.toNat
  have e3 := familyDev_le lo hi F.toNat (-A).toNat f₀.toNat (-a₀).toNat
  have e4 := familyDev_le lo hi (-A).toNat F.toNat (-a₀).toNat f₀.toNat
  have s1 := toNat_natAbs_add A a₀
  have s2 := toNat_natAbs_add F f₀
  unfold bandDev
  generalize ((A.toNat : ℤ) - a₀.toNat).natAbs = p at *
  generalize (((-A).toNat : ℤ) - (-a₀).toNat).natAbs = q at *
  generalize ((F.toNat : ℤ) - f₀.toNat).natAbs = r at *
  generalize (((-F).toNat : ℤ) - (-f₀).toNat).natAbs = t at *
  omega

/-! ### Caps -/

/-- The clipped signed count of a column pair with `u` low and `w` high marks under the cap `L`. -/
def clipSigned (u w L : ℕ) : ℤ := (min u L : ℕ) - (min w L : ℕ)

/-- The unsigned excess beyond the cap, `(u − L)^+ + (w − L)^+`. -/
def capExcess (u w L : ℕ) : ℕ := (u - L) + (w - L)

/-- The signed excess beyond the cap, `(u − L)^+ − (w − L)^+`. -/
def sCapExcess (u w L : ℕ) : ℤ := ((u - L : ℕ) : ℤ) - (w - L : ℕ)

theorem clipSigned_add_sCapExcess (u w L : ℕ) :
    clipSigned u w L + sCapExcess u w L = (u : ℤ) - w := by
  unfold clipSigned sCapExcess; omega

theorem abs_sCapExcess_le (u w L : ℕ) : |sCapExcess u w L| ≤ (capExcess u w L : ℤ) := by
  unfold sCapExcess capExcess; rw [abs_le]; omega

theorem natAbs_clipSigned_le (u w L : ℕ) : (clipSigned u w L).natAbs ≤ L := by
  unfold clipSigned; omega

/-- **The permanent marks of the private and shared caps** (§7.1, from part 1): if every private
cap is at least the common cap `L ≥ 1`, the shared excesses, the private roots' tails beyond `L`
and the private excesses together hold exactly `raw − min(raw, L)` marks, and the final comparison
sees `min(raw, L)`. -/
theorem shared_excess {α ι : Type*} (K : ι → ℕ) {L : ℕ} (src : ι → SlotTree α) (m : α → Bool)
    (hL : 1 ≤ L) (G : SlotTree ι) (hK : ∀ s ∈ G.slots, L ≤ K s) :
    (sharedPass K L src m G).count true = min ((bindTree src G).raw m) L ∧
      ((sharedEmits K L src m G).map (List.count true)).sum +
          (G.slots.map fun s => (clipTail K L src m s).count true +
            ((capEmits (K s) m (src s)).map (List.count true)).sum).sum =
        (bindTree src G).raw m - L := by
  have h1 := count_sharedPass K L src m hL G hK
  have h2 := count_shared_conserve K L src m G
  refine ⟨h1, ?_⟩
  omega

/-! ### Squared deviations and the estimates -/

variable {ι : Type*} [Fintype ι]

/-- The squared deviations `Σ_c (y_c − μ)²` of column counts `y` from a reference value `μ`. -/
def sqDev (y : ι → ℕ) (μ : ℝ) : ℝ := ∑ c, ((y c : ℝ) - μ) ^ 2

theorem sqDev_nonneg (y : ι → ℕ) (μ : ℝ) : 0 ≤ sqDev y μ :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Clipping fixes a reference below the cap and is 1-Lipschitz:
`|min(u, L) − min(w, L) − (μ_u − μ_w)| ≤ |u − μ_u| + |w − μ_w|`. -/
theorem abs_clipSigned_sub_le (u w L : ℕ) {μu μw : ℝ} (hu : μu ≤ L) (hw : μw ≤ L) :
    |(clipSigned u w L : ℝ) - (μu - μw)| ≤ |(u : ℝ) - μu| + |(w : ℝ) - μw| := by
  have h1 := clip_lipschitz (u : ℝ) μu L
  have h2 := clip_lipschitz (w : ℝ) μw L
  rw [min_eq_left hu] at h1
  rw [min_eq_left hw] at h2
  have hc : (clipSigned u w L : ℝ) = min (u : ℝ) L - min (w : ℝ) L := by
    unfold clipSigned; push_cast; rfl
  rw [hc]
  calc |min (u : ℝ) L - min (w : ℝ) L - (μu - μw)|
      = |(min (u : ℝ) L - μu) - (min (w : ℝ) L - μw)| := by ring_nf
    _ ≤ |min (u : ℝ) L - μu| + |min (w : ℝ) L - μw| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

theorem sq_clipSigned_sub_le (u w L : ℕ) {μu μw : ℝ} (hu : μu ≤ L) (hw : μw ≤ L) :
    ((clipSigned u w L : ℝ) - (μu - μw)) ^ 2 ≤ 2 * (((u : ℝ) - μu) ^ 2 + ((w : ℝ) - μw) ^ 2) := by
  have h := abs_clipSigned_sub_le u w L hu hw
  have h0 : 0 ≤ |(clipSigned u w L : ℝ) - (μu - μw)| := abs_nonneg _
  have hsq : ((clipSigned u w L : ℝ) - (μu - μw)) ^ 2 ≤ (|(u : ℝ) - μu| + |(w : ℝ) - μw|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ h0 h 2
  refine hsq.trans ?_
  have := sq_abs ((u : ℝ) - μu)
  have := sq_abs ((w : ℝ) - μw)
  nlinarith [sq_nonneg (|(u : ℝ) - μu| - |(w : ℝ) - μw|)]

/-- `Σ_c √(q_c) ≤ √(N Σ_c q_c)`. -/
theorem sum_sqrt_le (q : ι → ℝ) (hq : ∀ c, 0 ≤ q c) :
    ∑ c, √(q c) ≤ √(Fintype.card ι * ∑ c, q c) := by
  have h := sum_abs_le_sqrt (s := univ) (fun c => √(q c))
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), card_univ] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact sum_congr rfl fun c _ => Real.sq_sqrt (hq c)

/-- `|a| + |b| + |c| + |d| ≤ 2 √(a² + b² + c² + d²)`. -/
theorem abs_four_le (a b c d : ℝ) :
    |a| + |b| + |c| + |d| ≤ 2 * √(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h0 : 0 ≤ |a| + |b| + |c| + |d| := by positivity
  rw [show (2 : ℝ) * √(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = √(4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  apply Real.le_sqrt_of_sq_le
  have ha := sq_abs a
  have hb := sq_abs b
  have hc := sq_abs c
  have hd := sq_abs d
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|a| - |d|),
    sq_nonneg (|b| - |c|), sq_nonneg (|b| - |d|), sq_nonneg (|c| - |d|)]

section Pass

variable (u w uF wF : ι → ℕ) (L K : ℕ) {μu μw μuF μwF : ℝ}

/-- **All survivors** (§7.3): if the caps are above the reference values, the survivors of the
pass number at most `2 √(N σ) + N |μ_A + μ_F|`, with `σ` the four squared deviations and
`μ_A = μ_u − μ_w`, `μ_F = μ_{uF} − μ_{wF}`. For an unpaired pass (`uF = wF = 0`, references `0`)
these are the `Σ |A|` outputs of the signed comparison. -/
theorem pass_survivors_le (hu : μu ≤ L) (hw : μw ≤ L) (huF : μuF ≤ K) (hwF : μwF ≤ K) :
    ∑ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) 0 : ℝ) ≤
      2 * √(Fintype.card ι * (sqDev u μu + sqDev w μw + sqDev uF μuF + sqDev wF μwF)) +
        Fintype.card ι * |μu - μw + (μuF - μwF)| := by
  have hpt : ∀ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) 0 : ℝ) ≤
      2 * √(((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2 + ((uF c : ℝ) - μuF) ^ 2 +
        ((wF c : ℝ) - μwF) ^ 2) + |μu - μw + (μuF - μwF)| := by
    intro c
    rw [survAbove_zero]
    have hA := abs_clipSigned_sub_le (u c) (w c) L hu hw
    have hF := abs_clipSigned_sub_le (uF c) (wF c) K huF hwF
    have h4 := abs_four_le ((u c : ℝ) - μu) ((w c : ℝ) - μw) ((uF c : ℝ) - μuF) ((wF c : ℝ) - μwF)
    have habs : ((clipSigned (u c) (w c) L + clipSigned (uF c) (wF c) K).natAbs : ℝ) =
        |(clipSigned (u c) (w c) L : ℝ) + clipSigned (uF c) (wF c) K| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [habs]
    calc |(clipSigned (u c) (w c) L : ℝ) + clipSigned (uF c) (wF c) K|
        = |((clipSigned (u c) (w c) L : ℝ) - (μu - μw)) +
            ((clipSigned (uF c) (wF c) K : ℝ) - (μuF - μwF)) + (μu - μw + (μuF - μwF))| := by
          ring_nf
      _ ≤ |(clipSigned (u c) (w c) L : ℝ) - (μu - μw)| +
            |(clipSigned (uF c) (wF c) K : ℝ) - (μuF - μwF)| + |μu - μw + (μuF - μwF)| :=
          abs_add_three _ _ _
      _ ≤ _ := by linarith
  calc ∑ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) 0 : ℝ)
      ≤ ∑ c, (2 * √(((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2 + ((uF c : ℝ) - μuF) ^ 2 +
          ((wF c : ℝ) - μwF) ^ 2) + |μu - μw + (μuF - μwF)|) := sum_le_sum fun c _ => hpt c
    _ = 2 * ∑ c, √(((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2 + ((uF c : ℝ) - μuF) ^ 2 +
          ((wF c : ℝ) - μwF) ^ 2) + Fintype.card ι * |μu - μw + (μuF - μwF)| := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        refine (sum_sqrt_le _ fun c => by positivity).trans (le_of_eq ?_)
        unfold sqDev
        simp only [sum_add_distrib]

/-- **Survivors beyond a rank** (§7.3): for `z > 0` with `z ≥ 2|μ_A|` and `z ≥ 2|μ_F|`, and caps
above the references, the survivors at ranks above `z` number at most `σ / z`. -/
theorem pass_tail_le (hu : μu ≤ L) (hw : μw ≤ L) (huF : μuF ≤ K) (hwF : μwF ≤ K) {z : ℕ}
    (hz : 0 < z) (hA : 2 * |μu - μw| ≤ z) (hF : 2 * |μuF - μwF| ≤ z) :
    ∑ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) z : ℝ) ≤
      (sqDev u μu + sqDev w μw + sqDev uF μuF + sqDev wF μwF) / z := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  -- one signed count beyond `z`
  have one : ∀ (x : ℤ) (μ : ℝ), 2 * |μ| ≤ z →
      ((x.natAbs - z : ℕ) : ℝ) ≤ ((x : ℝ) - μ) ^ 2 / (2 * z) := by
    intro x μ hμ
    rcases le_total 0 x with hx | hx
    · have hcast : ((x.natAbs - z : ℕ) : ℝ) = max ((x : ℝ) - z) 0 := by
        rcases le_total x.natAbs z with h | h
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, eq_comm, max_eq_right]
          have : (x : ℝ) ≤ z := by
            have : x ≤ (z : ℤ) := by omega
            exact_mod_cast this
          linarith
        · rw [Nat.cast_sub h, max_eq_left]
          · have : (x.natAbs : ℝ) = x := by
              rw [Nat.cast_natAbs]; push_cast; exact abs_of_nonneg (by exact_mod_cast hx)
            rw [this]
          · have : (z : ℤ) ≤ x := by omega
            have : (z : ℝ) ≤ x := by exact_mod_cast this
            linarith
      rw [hcast]
      exact tail_le_sq hz' (by linarith [le_abs_self μ])
    · have hcast : ((x.natAbs - z : ℕ) : ℝ) = max (-(x : ℝ) - z) 0 := by
        rcases le_total x.natAbs z with h | h
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, eq_comm, max_eq_right]
          have : -(x : ℝ) ≤ z := by
            have : -x ≤ (z : ℤ) := by omega
            exact_mod_cast this
          linarith
        · rw [Nat.cast_sub h, max_eq_left]
          · have : (x.natAbs : ℝ) = -x := by
              rw [Nat.cast_natAbs]; push_cast; exact abs_of_nonpos (by exact_mod_cast hx)
            rw [this]
          · have : (z : ℤ) ≤ -x := by omega
            have : (z : ℝ) ≤ -x := by exact_mod_cast this
            linarith
      rw [hcast]
      have := tail_le_sq (y := -(x : ℝ)) (m := -μ) hz' (by linarith [neg_abs_le μ])
      calc max (-(x : ℝ) - z) 0 ≤ (-(x : ℝ) - -μ) ^ 2 / (2 * z) := this
        _ = ((x : ℝ) - μ) ^ 2 / (2 * z) := by ring
  have hpt : ∀ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) z : ℝ) ≤
      (((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2 + ((uF c : ℝ) - μuF) ^ 2 +
        ((wF c : ℝ) - μwF) ^ 2) / z := by
    intro c
    have hle := survAbove_le (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) z
    have hle' : (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) z : ℝ) ≤
        (((clipSigned (u c) (w c) L).natAbs - z : ℕ) : ℝ) +
          (((clipSigned (uF c) (wF c) K).natAbs - z : ℕ) : ℝ) := by exact_mod_cast hle
    have h1 := one (clipSigned (u c) (w c) L) (μu - μw) hA
    have h2 := one (clipSigned (uF c) (wF c) K) (μuF - μwF) hF
    have s1 := sq_clipSigned_sub_le (u c) (w c) L hu hw
    have s2 := sq_clipSigned_sub_le (uF c) (wF c) K huF hwF
    refine hle'.trans ?_
    have e1 : ((clipSigned (u c) (w c) L : ℝ) - (μu - μw)) ^ 2 / (2 * z) ≤
        (((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2) / z := by
      rw [div_le_div_iff₀ (by positivity) hz']; nlinarith
    have e2 : ((clipSigned (uF c) (wF c) K : ℝ) - (μuF - μwF)) ^ 2 / (2 * z) ≤
        (((uF c : ℝ) - μuF) ^ 2 + ((wF c : ℝ) - μwF) ^ 2) / z := by
      rw [div_le_div_iff₀ (by positivity) hz']; nlinarith
    have : (((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2 + ((uF c : ℝ) - μuF) ^ 2 +
        ((wF c : ℝ) - μwF) ^ 2) / z = (((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2) / z +
          (((uF c : ℝ) - μuF) ^ 2 + ((wF c : ℝ) - μwF) ^ 2) / z := by ring
    rw [this]
    linarith
  calc ∑ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) z : ℝ)
      ≤ ∑ c, (((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2 + ((uF c : ℝ) - μuF) ^ 2 +
          ((wF c : ℝ) - μwF) ^ 2) / z := sum_le_sum fun c _ => hpt c
    _ = _ := by rw [← sum_div]; unfold sqDev; simp only [sum_add_distrib]

/-- **The unsigned excess** (§7.3, "for a cap above twice the mean"): if `L > 0`, `K > 0` and the
caps are at least twice the references, the marks beyond the caps number at most
`(σ_u + σ_w)/(2L) + (σ_{uF} + σ_{wF})/(2K)`. -/
theorem pass_excess_le (hL : 0 < L) (hK : 0 < K) (hu : 2 * μu ≤ L) (hw : 2 * μw ≤ L)
    (huF : 2 * μuF ≤ K) (hwF : 2 * μwF ≤ K) :
    ∑ c, ((capExcess (u c) (w c) L : ℝ) + capExcess (uF c) (wF c) K) ≤
      (sqDev u μu + sqDev w μw) / (2 * L) + (sqDev uF μuF + sqDev wF μwF) / (2 * K) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have one : ∀ (y : ℕ) (M : ℕ) (μ : ℝ), (0 : ℝ) < M → 2 * μ ≤ M →
      ((y - M : ℕ) : ℝ) ≤ ((y : ℝ) - μ) ^ 2 / (2 * M) := by
    intro y M μ hM hμ
    have : ((y - M : ℕ) : ℝ) = max ((y : ℝ) - M) 0 := by
      rcases le_total y M with h | h
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, eq_comm, max_eq_right]
        have : (y : ℝ) ≤ M := by exact_mod_cast h
        linarith
      · rw [Nat.cast_sub h, max_eq_left]
        have : (M : ℝ) ≤ y := by exact_mod_cast h
        linarith
    rw [this]
    exact tail_le_sq hM hμ
  have hpt : ∀ c, ((capExcess (u c) (w c) L : ℝ) + capExcess (uF c) (wF c) K) ≤
      (((u c : ℝ) - μu) ^ 2 + ((w c : ℝ) - μw) ^ 2) / (2 * L) +
        (((uF c : ℝ) - μuF) ^ 2 + ((wF c : ℝ) - μwF) ^ 2) / (2 * K) := by
    intro c
    unfold capExcess
    push_cast
    have := one (u c) L μu hL' hu
    have := one (w c) L μw hL' hw
    have := one (uF c) K μuF hK' huF
    have := one (wF c) K μwF hK' hwF
    rw [add_div, add_div]
    linarith
  refine (sum_le_sum fun c _ => hpt c).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_div, ← sum_div]
  unfold sqDev
  simp only [sum_add_distrib]

/-- **Signed conservation at a pass**: the signed survivors and the signed excesses together carry
the arriving signed total `Σ_c (u − w + uF − wF)`. -/
theorem pass_signed_eq :
    ∑ c, sSurvAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) 0 +
        ∑ c, (sCapExcess (u c) (w c) L + sCapExcess (uF c) (wF c) K) =
      ∑ c, ((u c : ℤ) - w c + ((uF c : ℤ) - wF c)) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [sSurvAbove_zero]
  have h1 := clipSigned_add_sCapExcess (u c) (w c) L
  have h2 := clipSigned_add_sCapExcess (uF c) (wF c) K
  linarith

/-- **A band of ranks** `[z, 2z)` (for (eq:band)): with `z₀ > 0`, `z₀ ≥ 2|μ_A|, 2|μ_F|` and caps
above the references, `z` times the survivors in the band is at most
`2σ + (z₀ + 1) Σ survivors`. -/
theorem pass_band_le (hu : μu ≤ L) (hw : μw ≤ L) (huF : μuF ≤ K) (hwF : μwF ≤ K) {z₀ : ℝ}
    (hz₀ : 0 < z₀) (hA : 2 * |μu - μw| ≤ z₀) (hF : 2 * |μuF - μwF| ≤ z₀) {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ) * ∑ c, ((survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) (z - 1) -
        survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) (2 * z - 1) : ℕ) : ℝ) ≤
      2 * (sqDev u μu + sqDev w μw + sqDev uF μuF + sqDev wF μwF) +
        (z₀ + 1) * ∑ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) 0 : ℝ) := by
  set σ := sqDev u μu + sqDev w μw + sqDev uF μuF + sqDev wF μwF with hσ
  have hσ0 : 0 ≤ σ := by
    have := sqDev_nonneg u μu; have := sqDev_nonneg w μw
    have := sqDev_nonneg uF μuF; have := sqDev_nonneg wF μwF
    linarith
  set s := fun z' => ∑ c, (survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) z' : ℝ)
    with hs
  have hband : ∑ c, ((survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) (z - 1) -
      survAbove (clipSigned (u c) (w c) L) (clipSigned (uF c) (wF c) K) (2 * z - 1) : ℕ) : ℝ) ≤
      s (z - 1) := by
    refine sum_le_sum fun c _ => ?_
    exact_mod_cast Nat.sub_le _ _
  have hs0 : ∀ z', 0 ≤ s z' := fun z' => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmono : s (z - 1) ≤ s 0 :=
    sum_le_sum fun c _ => by exact_mod_cast survAbove_anti _ _ (Nat.zero_le (z - 1))
  have hz' : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  rcases le_or_gt z₀ ((z - 1 : ℕ) : ℝ) with h | h
  · -- above the mean scale: the tail bound at `z − 1`
    have hz1 : 0 < z - 1 := by
      have : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := lt_of_lt_of_le hz₀ h
      exact_mod_cast this
    have ht := pass_tail_le u w uF wF L K hu hw huF hwF hz1 (by linarith) (by linarith)
    have hz1' : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast hz1
    have hzz : (z : ℝ) ≤ 2 * ((z - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hz]; push_cast
      have : (2 : ℝ) ≤ z := by
        have : 2 ≤ z := by omega
        exact_mod_cast this
      linarith
    have key : (z : ℝ) * s (z - 1) ≤ 2 * σ := by
      have h1 : s (z - 1) * ((z - 1 : ℕ) : ℝ) ≤ σ := by
        rw [← le_div_iff₀ hz1']; exact ht
      nlinarith [hs0 (z - 1)]
    have := hs0 0
    nlinarith
  · -- below the mean scale: the band holds at most all survivors
    have hzlt : (z : ℝ) < z₀ + 1 := by
      rw [Nat.cast_sub hz] at h; push_cast at h; linarith
    have h1 : (z : ℝ) * ∑ c, ((survAbove (clipSigned (u c) (w c) L)
        (clipSigned (uF c) (wF c) K) (z - 1) - survAbove (clipSigned (u c) (w c) L)
        (clipSigned (uF c) (wF c) K) (2 * z - 1) : ℕ) : ℝ) ≤ (z₀ + 1) * s 0 := by
      have hb0 : 0 ≤ ∑ c, ((survAbove (clipSigned (u c) (w c) L)
          (clipSigned (uF c) (wF c) K) (z - 1) - survAbove (clipSigned (u c) (w c) L)
          (clipSigned (uF c) (wF c) K) (2 * z - 1) : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      calc _ ≤ (z : ℝ) * s 0 := mul_le_mul_of_nonneg_left (hband.trans hmono) hz'
        _ ≤ (z₀ + 1) * s 0 := mul_le_mul_of_nonneg_right hzlt.le (hs0 0)
    linarith

end Pass

/-- **The raw means and the signed total**: with the reference values the raw means,
`N((μ_u − μ_w) + (μ_{uF} − μ_{wF})) = Σ_c (u − w + uF − wF)`. -/
theorem mean_signed_eq (u w uF wF : ι → ℕ) :
    (Fintype.card ι : ℝ) * ((∑ c, (u c : ℝ)) / Fintype.card ι - (∑ c, (w c : ℝ)) / Fintype.card ι +
      ((∑ c, (uF c : ℝ)) / Fintype.card ι - (∑ c, (wF c : ℝ)) / Fintype.card ι)) =
      ∑ c, ((u c : ℝ) - w c + ((uF c : ℝ) - wF c)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [sum_add_distrib, sum_sub_distrib]
    field_simp

/-- A raw mean of nonnegative counts is at most their total over `N`, and the companion's signed
mean is at most its total marks over `N`. -/
theorem abs_mean_sub_le (uF wF : ι → ℕ) :
    |(∑ c, (uF c : ℝ)) / Fintype.card ι - (∑ c, (wF c : ℝ)) / Fintype.card ι| ≤
      (∑ c, ((uF c : ℝ) + wF c)) / Fintype.card ι := by
  have h1 : 0 ≤ (∑ c, (uF c : ℝ)) / Fintype.card ι := by positivity
  have h2 : 0 ≤ (∑ c, (wF c : ℝ)) / Fintype.card ι := by positivity
  rw [sum_add_distrib, add_div, abs_le]
  constructor <;> linarith

end Routing

end ExplicitMajority
