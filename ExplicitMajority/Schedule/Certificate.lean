import ExplicitMajority.Schedule.Prices

/-!
# Kernel-checked comparisons for the limiting prefix

The finite computations reduce rational arithmetic in the Lean kernel. Each
batch records three excesses. The soundness argument transfers the rational
bounds to the real γ, then to the pre-copy ceiling in the original units.
-/

namespace ExplicitMajority.Schedule

open Line Family

def count (f : Family) : ℕ := 3 * (prefixPrices.filter (·.family = f)).length

theorem counts :
    3 * prefixPrices.length = 234 ∧
    [first, signed, ordinary, delayedCap, companion, switch3, specialCap, specialFull].map count =
      [3, 39, 39, 72, 42, 6, 30, 3] := by decide +kernel

set_option maxHeartbeats 800000 in
theorem prefix_checked : prefixPrices.all Batch.passes = true := by decide +kernel

theorem receiver_mem {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 15) : i ∈ receivers :=
  List.mem_map.mpr ⟨i-2, List.mem_range.mpr (by omega), by omega⟩

theorem Batch.sound {p : Batch} (h : p.passes = true) {x : Line}
    (hx : x ∈ [p.a, p.b, p.c]) : x.value ≤ -(margin p.family : ℝ) := by
  simp only [passes, decide_eq_true_eq] at h
  have ht : x.upper ≤ -margin p.family := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  exact x.value_le_upper.trans (by exact_mod_cast ht)

/-- All listed endpoints through receiver 15, with the margin for their own family. -/
theorem prefix_bound {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 15) {p : Batch} (hp : p ∈ prices i)
    {x : Line} (hx : x ∈ [p.a, p.b, p.c]) :
    preCopy + v * x.value ≤ preCopy - v * (margin p.family : ℝ) := by
  have hm : p ∈ prefixPrices := List.mem_flatMap.mpr ⟨i, receiver_mem hi hj, hp⟩
  have h := Batch.sound (List.all_eq_true.mp prefix_checked p hm) hx
  have hv : 0 ≤ v := by linarith [v_bounds.1]
  linarith [mul_le_mul_of_nonneg_left h hv]

/-- Required strict margins for the cutoff, the forward cut, arrivals, cap
volumes, the two switches, and tall and special private caps. -/
def geometry (i : ℕ) : List Line :=
  let s := length i
  let e := saving (i-1)
  let noise := u (i+1) + e
  let height := u i + saving (i-2) + drop i
  let cap := if i = 3 then 2*s else tall i
  [flat (cut i), flat (width i - saving i - u i + u (i+1))] ++
  (if i = 2 then [flat (1 - u 3 - saving 1)]
    else [arrival i - delayed i, flat (2 + drop i - max (max s cap) (special i))]) ++
  (if 4 ≤ i then
    [flat (tall i - s), flat (cut i + 2*tall i - u (i-2) - drop i + drop (i-2))]
    else []) ++
  (if i % 2 = 0 then [timesGamma (s - noise) - flat (s - noise + e)]
    else if i = 3 then [flat (height - (s + 1/10))]
    else if i ≤ 13 then
      [flat (special i - s), flat (height - special i),
       flat (cut i + 2*special i - u i - height + (special i - s))]
    else [])

def separated (p : Line) : Bool := decide ((-p).upper < -0.0000020689)

theorem geometry_checked : (receivers.flatMap geometry).all separated = true := by decide +kernel

theorem geometry_bound {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 15) {p : Line} (hp : p ∈ geometry i) :
    0.0000020689 < p.value := by
  have he := List.all_eq_true.mp geometry_checked p (List.mem_flatMap.mpr
    ⟨i, receiver_mem hi hj, hp⟩)
  have hq := of_decide_eq_true (show decide ((-p).upper < -0.0000020689) = true from he)
  have h : ((-p).upper : ℝ) < -0.0000020689 := by
    have := Rat.cast_lt (K := ℝ) |>.mpr hq
    norm_num at this
    linarith
  have hv : (-p).value = -p.value := by
    change ((-p.fixed : ℚ) : ℝ) + ((-p.slope : ℚ) : ℝ) * γ = _
    unfold value
    push_cast
    ring
  linarith [(-p).value_le_upper]

/-- The limiting normalized recurrence agrees with the stated first cap and
arrival, including the exceptional first saving. -/
theorem first_arrival :
    preCopy + v * (arrival 2).value =
      (γ - 1) * (2 - 2*v) + (1 - v * (u 3 : ℝ)) - v * (saving 1 : ℝ) := by
  have hv : 0 < v := by linarith [v_bounds.1]
  rw [arrival, Line.value_sub, Line.value_flat, invV_value]
  unfold preCopy
  push_cast
  field_simp
  ring

theorem next_arrival (i : ℕ) (hi : 2 ≤ i) :
    (arrival (i+1)).value = (arrival i).value + (γ-1) * (length i : ℝ) +
      (width i : ℝ) - (saving i : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i-2, by omega⟩
  rw [arrival, Line.value_add, Line.value_add, Line.value_flat, Line.value_timesGamma]
  push_cast
  ring

theorem parameters :
    previous 14 = total ∧
    1 - ((List.range 12).map (fun j => (2:ℚ)^j * drop (j+2))).sum = 0.13559352 ∧
    0.02500466 - total = (0.00000345 : ℚ) := by decide +kernel

end ExplicitMajority.Schedule
