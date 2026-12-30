import ExplicitMajority.Global.Exponent

/-!
# The limiting price list through receiver 15

All cost entries are excesses above the target pre-copy exponent, divided by v.
Subtracting the target at the first pass cancels the quadratic term in γ. Thus
both coordinates of each affine price are exact rationals. We only round γ when
testing the final inequality.

The list records the three branches at the extremal ordinals of each family.
It concerns the limiting schedule c = 0. The connection from output wiring to
these families and the finite-pass perturbation are separate obligations.
-/

namespace ExplicitMajority.Schedule

structure Line where
  fixed : ℚ
  slope : ℚ
  deriving Repr

namespace Line

def flat (a : ℚ) : Line := ⟨a, 0⟩
def timesGamma (b : ℚ) : Line := ⟨0, b⟩
instance : Add Line := ⟨fun a b => ⟨a.fixed + b.fixed, a.slope + b.slope⟩⟩
instance : Sub Line := ⟨fun a b => ⟨a.fixed - b.fixed, a.slope - b.slope⟩⟩
instance : Neg Line := ⟨fun a => ⟨-a.fixed, -a.slope⟩⟩

noncomputable def value (p : Line) : ℝ := p.fixed + p.slope * γ

def upper (p : Line) : ℚ := p.fixed + p.slope *
  (if 0 ≤ p.slope then 5.270559453959663799 else 5.270559453959663797)

@[simp] theorem value_flat (q : ℚ) : (flat q).value = q := by simp [value, flat]

@[simp] theorem value_timesGamma (q : ℚ) : (timesGamma q).value = q * γ := by
  simp [value, timesGamma]

@[simp] theorem value_add (p q : Line) : (p+q).value = p.value + q.value := by
  change ((p.fixed + q.fixed : ℚ) : ℝ) + ((p.slope + q.slope : ℚ) : ℝ) * γ = _
  unfold value
  push_cast
  ring

@[simp] theorem value_sub (p q : Line) : (p-q).value = p.value - q.value := by
  change ((p.fixed - q.fixed : ℚ) : ℝ) + ((p.slope - q.slope : ℚ) : ℝ) * γ = _
  unfold value
  push_cast
  ring

theorem value_le_upper (p : Line) : p.value ≤ p.upper := by
  unfold upper value
  split
  · rename_i h
    have hp : (0 : ℝ) ≤ p.slope := by exact_mod_cast h
    norm_num
    linarith [mul_le_mul_of_nonneg_left gamma_bounds.2.le hp]
  · rename_i h
    have hp : (p.slope : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    norm_num
    linarith [mul_le_mul_of_nonpos_left gamma_bounds.1.le hp]

end Line

open Line

def beta2 : ℚ := 10.71017556257
def beta4 : ℚ := 11.52790660158
def beta64 : ℚ := 13.66425806
def omega2 : ℚ := 1.506057465
def omega4 : ℚ := 1.719748509
def omega64 : ℚ := 2.59226567
def kappa64 : ℚ := 2.31361858

def drop : ℕ → ℚ
  | 5 => 0.01222513
  | 7 => 0.01082054
  | 9 => 0.00166361
  | 11 => 0.00025421
  | 13 => 0.00003772
  | _ => 0

def special : ℕ → ℚ
  | 5 => 0.16608890
  | 7 => 0.04606130
  | 9 => 0.00709562
  | 11 => 0.00109422
  | 13 => 0.00016950
  | _ => 0

def tall : ℕ → ℚ
  | 4 => 0.625
  | 5 => 0.32
  | 6 => 0.15
  | 7 => 0.07
  | 8 => 0.033
  | 9 => 0.012
  | 10 => 0.005
  | 11 => 0.002
  | 12 => 0.00075
  | 13 => 0.0003
  | 14 => 0.00013
  | 15 => 0.00005
  | _ => 0

def total : ℚ := 0.02500121
def target : ℚ := 0.02500466
def invV : Line := flat (2/3 - total/3) + timesGamma 2

theorem invV_value : invV.value = v⁻¹ := by
  simp only [invV, value_add, value_flat, value_timesGamma, total, v, inv_inv]
  norm_num
  ring

/-- uᵢ/v for i ≥ 2. The exceptional first width is handled in invV. -/
def u : ℕ → ℚ
  | 0 | 1 => 0
  | 2 => 1
  | i+3 => (u (i+2) - drop (i+2)) / 2

def length (i : ℕ) := 2 * (u i - u (i+1))
def width (i : ℕ) := u i - u (i+2)
def saving (i : ℕ) : ℚ := if i%2 = 0 then 0 else u (i+2) - u (i+3)

def previous : ℕ → ℚ
  | 0 => 0
  | i+1 => previous i + drop i

def cut (i : ℕ) := target - previous i - drop i

/-- The normalized arrival price, with the target subtracted. -/
def arrival : ℕ → Line
  | 0 | 1 => flat 0
  | 2 => flat (2 - u 3 - saving 1) - invV
  | i+3 =>
    let j := i+2
    arrival j + timesGamma (length j) + flat (width j - saving j - length j)

def full (i : ℕ) := arrival i + timesGamma (length i)

def delayed (i : ℕ) : Line :=
  let j := i-2
  if j = 1 then flat 2 - invV
  else if j = 2 then full 2
  else full j + flat (u j - length j)

inductive Family
  | first | signed | ordinary | delayedCap | companion | switch3 | specialCap | specialFull
  deriving Repr, DecidableEq

open Family

def margin : Family → ℚ
  | first => 0.00000305
  | signed => 0.00000300
  | ordinary => 0.00000305
  | delayedCap => 0.00002155
  | companion => 0.00002745
  | switch3 => 0.00000305
  | specialCap => 0.00000282
  | specialFull => 0.00001285

structure Batch where
  family : Family
  a : Line
  b : Line
  c : Line
  deriving Repr

def block (f : Family) (i : ℕ) (base : Line) (scale cutoff beta omega : ℚ) : Batch :=
  let effective := scale - drop i
  ⟨f, base + timesGamma effective - flat (beta*cutoff),
    base + flat (omega * (effective - cutoff)), base⟩

def ordinals (f : Family) (i : ℕ) (base : Line) (low high noise beta omega gain : ℚ) : Batch :=
  let d := cut i
  ⟨f, base + timesGamma (2*low - drop i) + flat (beta * (noise - d - low)),
    base + timesGamma high + flat (omega * (noise - d - gain - drop i)),
    base + timesGamma high⟩

def common (i : ℕ) : List Batch :=
  let s := length i
  if i = 2 then
    let gain := u 2 - u 3 - saving 1
    let turn := 1 - u 3 - saving 1
    [⟨first, full i + flat (kappa64*s),
       full i + timesGamma s - flat (beta64*target + gain),
       full i + timesGamma s - flat (beta64*(target + turn/2))⟩]
  else
    [⟨signed,
      full i + timesGamma (u i - drop i) + flat (u i - s - beta64 * cut i),
      full i + flat (omega64 * (u i - cut i - drop i)), full i⟩,
     block ordinary i (full i) s (target - previous i) beta64 omega64]

def delayedPrices (i : ℕ) : List Batch :=
  if i < 4 then [] else
    let s := tall i
    let d := cut i + 2*s - u (i-2) - drop i + drop (i-2)
    [block delayedCap i (delayed i + timesGamma s) s d beta2 omega2,
     ordinals delayedCap i (delayed i) (u i) s (u i) beta2 omega2 0]

def companionPrices (i : ℕ) : List Batch :=
  if i % 2 = 1 then [] else
    let j := i-1
    let noise := u (j+2) + saving j
    let base := arrival i + flat (saving j)
    let height := if j = 1 then 2 - u 3 else width j - drop j
    [ordinals companion i base noise height noise beta2 omega2 0,
     block companion i (base + timesGamma noise) noise (cut i) beta64 omega64]

def specialPrices (i : ℕ) : List Batch :=
  if i % 2 = 0 then [] else
    let height := u i + saving (i-2) + drop i
    if i = 3 then
      let z := length i + 1/10
      [ordinals switch3 i (arrival i) (length i) z (u i) beta64 omega64 0,
       ordinals switch3 i (arrival i) z height (u i) beta4 omega4 0]
    else if i ≤ 13 then
      let s := special i
      let gain := s - length i
      let d := cut i + 2*s - u i - height + gain
      [block specialCap i (arrival i + timesGamma s) s d beta2 omega2,
       ordinals specialCap i (arrival i) (u i) s (u i) beta2 omega2 gain]
    else [ordinals specialFull i (arrival i) (u i) height (u i) beta2 omega2 0]

def prices (i : ℕ) := common i ++ delayedPrices i ++ companionPrices i ++ specialPrices i

def Batch.passes (p : Batch) : Bool :=
  let limit := -margin p.family
  decide (p.a.upper ≤ limit ∧ p.b.upper ≤ limit ∧ p.c.upper ≤ limit)

def receivers := (List.range 14).map (· + 2)

def prefixPrices := receivers.flatMap prices

end ExplicitMajority.Schedule
