import ExplicitMajority.Return.Tree

/-!
# The error of a returned block

Manuscript, Lemma 9, the bound `M'E' ≲ M₀ E D^{c+η+θ-λ}` for each output type. The return tree
of a block of depth `S` is applied with the same wiring to a family of blocks `x b`. An output
type is a depth `t`, a histogram `h` and a kind: the individual outputs of the nodes of `(t, h)`,
or the sorted outputs of the nodes of `(t, h)` in a rank band `[ρ, 2ρ)` (`typeNodes`,
`bandMarks`). For each type, the positions per block times the marks over all blocks are at most
`max(1, t) A Σ_b |x_b|²` (`error_band`) or `A Σ_b |x_b|²` (`error_indiv`):

* the composed moment inequality gives `d_h Σ marks² ≤ |x_b|²` over the nodes of `(t, h)`;
* in a band, `ρ · (marks of rank in [ρ, 2ρ)) ≤ marks²` (`bandMarks_le`), the band estimate
  that `error_band` uses; the manuscript states it for the whole tail, "the marks of outer rank at
  least `ρ` number at most `Σy²/(ρ d_h)`", which bounds each band;
* there are at most `N_h` nodes of `(t, h)`, and `C_h = N_h/d_h` obeys the stopping tests.

Multiplying the positions per block by the layout factor `M₀/P` (lists per position) gives the
manuscript's `M'E'`, with `Σ_b |x_b|²` in place of `E D^{c+η}`, which the mixer supplies.
-/

namespace ExplicitMajority

open Formula

variable {q : ℕ}

/-- The stopped nodes of one output type: depth `t`, histogram `h`, kind `b`. -/
def typeNodes {β : Type*} (L : List (RNode q β)) (t : ℕ) (h : Fin q → ℕ) (b : Bool) :
    List (RNode q β) :=
  L.filter fun n => n.depth = t ∧ n.hist = h ∧ n.sorted = b

/-- The marks among the sorted outputs of a node with ranks `ρ, …, 2ρ - 1` (and at most `L'`):
output `i` of a sorted node is a mark exactly when `i ≤ marks` (`eval_nodeOuts_sorted`). -/
def bandMarks {β : Type*} (n : RNode q β) (ρ : ℕ) (x : β → Bool) : ℕ :=
  ((List.range' ρ ρ).filter fun i => i ≤ q ^ n.rem ∧ i ≤ n.marks x).length

theorem length_filter_range'_le (ρ m : ℕ) :
    ((List.range' ρ ρ).filter fun i => i ≤ m).length ≤ m + 1 - ρ := by
  have hnd : ((List.range' ρ ρ).filter fun i => i ≤ m).Nodup := (List.nodup_range' ..).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc ((List.range' ρ ρ).filter fun i => i ≤ m).toFinset.card ≤ (Finset.Icc ρ m).card :=
        Finset.card_le_card fun i hi => by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1,
            decide_eq_true_eq] at hi
          simp only [Finset.mem_Icc]
          omega
    _ = m + 1 - ρ := Nat.card_Icc ρ m

/-- In a rank band `[ρ, 2ρ)`, `ρ` times the marks is at most the square of the slice's marks. -/
theorem bandMarks_le {β : Type*} (n : RNode q β) {ρ : ℕ} (hρ : 1 ≤ ρ) (x : β → Bool) :
    ρ * bandMarks n ρ x ≤ n.marks x ^ 2 := by
  set m := n.marks x
  have h1 : bandMarks n ρ x ≤ ((List.range' ρ ρ).filter fun i => i ≤ m).length := by
    simp only [bandMarks, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun i _ hi => by
      simp only [decide_eq_true_eq] at hi ⊢
      exact hi.2
  have h2 := length_filter_range'_le ρ m
  rcases Nat.lt_or_ge m ρ with hlt | hge
  · have : bandMarks n ρ x = 0 := by omega
    rw [this]
    simp
  · calc ρ * bandMarks n ρ x ≤ ρ * (m + 1 - ρ) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ ≤ m * m := Nat.mul_le_mul hge (by omega)
      _ = m ^ 2 := (sq m).symm

theorem bitsOf_var {s : ℕ} (x : Pos q s → Bool) : bitsOf (fun u => Formula.var u) x = x := rfl

theorem histWeight_zero (d : Fin q → ℕ) : histWeight d 0 = 1 := by
  simp [histWeight]

/-- The composed moment inequality for one block, from the root. -/
theorem score_block [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ) (rots : Fin S → Fin q)
    (x : Pos q S → Bool) :
    ((returnNodes D A S rots 0 0 fun u => .var u).map fun n =>
      histWeight D.d n.hist * n.marks x ^ 2).sum ≤ wt x ^ 2 := by
  have := score_returnNodes D A x S rots 0 0 fun u => .var u
  rwa [histWeight_zero, one_mul, bitsOf_var] at this

/-- Over the nodes of one histogram, `d_h Σ f ≤ Σ_all d_{h_n} f` for nonnegative `f`. -/
theorem histWeight_mul_sum_type_le {β : Type*} (d : Fin q → ℕ) (L : List (RNode q β)) (t : ℕ)
    (h : Fin q → ℕ) (b : Bool) (f : RNode q β → ℕ) :
    histWeight d h * ((typeNodes L t h b).map f).sum ≤
      (L.map fun n => histWeight d n.hist * f n).sum := by
  rw [← List.sum_map_mul_left]
  calc ((typeNodes L t h b).map fun n => histWeight d h * f n).sum
      = ((typeNodes L t h b).map fun n => histWeight d n.hist * f n).sum := by
        refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
        simp only [typeNodes, List.mem_filter, decide_eq_true_eq] at hn
        rw [hn.2.2.1]
    _ ≤ (L.map fun n => histWeight d n.hist * f n).sum := by
        apply List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist)
        intro _ _
        exact Nat.zero_le _

theorem length_typeNodes_le {β : Type*} (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ)
    (rots : Fin S → Fin q) (w : Pos q S → Formula β) (t : ℕ) (h : Fin q → ℕ) (b : Bool) :
    (typeNodes (returnNodes D A S rots 0 0 w) t h b).length ≤ numWords t h := by
  refine le_trans ?_ (count_returnNodes_le D A S rots w t h)
  simp only [typeNodes, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun n _ hn => by
    simp only [decide_eq_true_eq] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩

/-- **The error of a rank band of sorted outputs.** For every family of blocks `x b`, every
rotation sequence and every band `[ρ, 2ρ)`, the sorted nodes of depth `t` and histogram `h` have
at most `|nodes| · ρ` positions per block in the band, and
`(|nodes| · ρ) · (marks in the band over all blocks) ≤ max(1, t) A Σ_b |x_b|²`. -/
theorem error_band [NeZero q] {ι : Type*} [Fintype ι] (D : DigitOp (Fin q)) (A : ℚ) (hA : 1 ≤ A)
    (S : ℕ) (rots : Fin S → Fin q) (x : ι → Pos q S → Bool) (t : ℕ) (h : Fin q → ℕ) {ρ : ℕ}
    (hρ : 1 ≤ ρ) :
    ((typeNodes (returnNodes D A S rots 0 0 fun u => .var u) t h true).length * ρ : ℚ) *
        ∑ b, ((((typeNodes (returnNodes D A S rots 0 0 fun u => .var u) t h true).map
          fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ) ≤
      max 1 (t : ℚ) * A * ∑ b, (wt (x b) : ℚ) ^ 2 := by
  set L := returnNodes D A S rots 0 0 fun u => .var u
  set T := typeNodes L t h true
  have hY : (0 : ℚ) ≤ ∑ b, (wt (x b) : ℚ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hT : T = []
  · rw [hT]
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    have : (0 : ℚ) ≤ max 1 (t : ℚ) * A := by positivity
    positivity
  obtain ⟨n₀, hn₀⟩ := List.exists_mem_of_ne_nil T hT
  have hn₀' : n₀ ∈ L ∧ n₀.depth = t ∧ n₀.hist = h ∧ n₀.sorted = true := by
    simpa [T, typeNodes] using hn₀
  have hC := histC_le_of_sorted D A hA S rots _ n₀ hn₀'.1 hn₀'.2.2.2
  rw [hn₀'.2.1, hn₀'.2.2.1] at hC
  -- for each block: d_h ρ (band marks) ≤ |x_b|²
  have hblock : ∀ b, histWeight D.d h * (ρ * ((T.map fun n => bandMarks n ρ (x b)).sum)) ≤
      wt (x b) ^ 2 := by
    intro b
    calc histWeight D.d h * (ρ * ((T.map fun n => bandMarks n ρ (x b)).sum))
        = histWeight D.d h * ((T.map fun n => ρ * bandMarks n ρ (x b)).sum) := by
          rw [List.sum_map_mul_left]
      _ ≤ histWeight D.d h * ((T.map fun n => n.marks (x b) ^ 2).sum) :=
          Nat.mul_le_mul_left _ (List.sum_le_sum fun n _ => bandMarks_le n hρ (x b))
      _ ≤ (L.map fun n => histWeight D.d n.hist * n.marks (x b) ^ 2).sum :=
          histWeight_mul_sum_type_le D.d L t h true _
      _ ≤ wt (x b) ^ 2 := score_block D A S rots (x b)
  have hsum : (histWeight D.d h : ℚ) * (ρ * ∑ b, (((T.map fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ)) ≤
      ∑ b, (wt (x b) : ℚ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by exact_mod_cast hblock b
  have hlen : (T.length : ℚ) ≤ numWords t h := by
    exact_mod_cast length_typeNodes_le D A S rots _ t h true
  have hW : (0 : ℚ) < histWeight D.d h := by exact_mod_cast histWeight_pos D.one_le_d h
  have hM : (0 : ℚ) ≤ ∑ b, (((T.map fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hρ' : (0 : ℚ) ≤ ρ := Nat.cast_nonneg _
  calc (T.length * ρ : ℚ) * ∑ b, (((T.map fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ)
      ≤ (numWords t h * ρ : ℚ) * ∑ b, (((T.map fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ) := by
        gcongr
    _ = histC D.d t h * ((histWeight D.d h : ℚ) *
          (ρ * ∑ b, (((T.map fun n => bandMarks n ρ (x b)).sum : ℕ) : ℚ))) := by
        simp only [histC]
        field_simp
    _ ≤ histC D.d t h * ∑ b, (wt (x b) : ℚ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsum
        unfold histC
        positivity
    _ ≤ max 1 (t : ℚ) * A * ∑ b, (wt (x b) : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hC hY

/-- **The error of the individual outputs.** For every family of blocks and every rotation
sequence, the individual nodes of depth `t` and histogram `h` have `|nodes| · q^{S-t}` positions
per block, and `(|nodes| · q^{S-t}) · (their marks over all blocks) ≤ A Σ_b |x_b|²`. -/
theorem error_indiv [NeZero q] {ι : Type*} [Fintype ι] (D : DigitOp (Fin q)) (A : ℚ)
    (hA : 1 ≤ A) (S : ℕ) (rots : Fin S → Fin q) (x : ι → Pos q S → Bool) (t : ℕ)
    (h : Fin q → ℕ) :
    ((typeNodes (returnNodes D A S rots 0 0 fun u => .var u) t h false).length *
          (q : ℚ) ^ (S - t)) *
        ∑ b, ((((typeNodes (returnNodes D A S rots 0 0 fun u => .var u) t h false).map
          fun n => n.marks (x b)).sum : ℕ) : ℚ) ≤
      A * ∑ b, (wt (x b) : ℚ) ^ 2 := by
  set L := returnNodes D A S rots 0 0 fun u => .var u
  set T := typeNodes L t h false
  have hY : (0 : ℚ) ≤ ∑ b, (wt (x b) : ℚ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hT : T = []
  · rw [hT]
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    have : (0 : ℚ) ≤ A := by linarith
    positivity
  obtain ⟨n₀, hn₀⟩ := List.exists_mem_of_ne_nil T hT
  have hn₀' : n₀ ∈ L ∧ n₀.depth = t ∧ n₀.hist = h ∧ n₀.sorted = false := by
    simpa [T, typeNodes] using hn₀
  have hC := histC_mul_le_of_indiv D A S rots _ n₀ hn₀'.1 hn₀'.2.2.2
  have hrem : n₀.rem = S - t := by
    have := depth_add_rem hn₀'.1
    omega
  rw [hn₀'.2.1, hn₀'.2.2.1, hrem] at hC
  have hblock : ∀ b, histWeight D.d h * ((T.map fun n => n.marks (x b)).sum) ≤ wt (x b) ^ 2 := by
    intro b
    calc histWeight D.d h * ((T.map fun n => n.marks (x b)).sum)
        ≤ histWeight D.d h * ((T.map fun n => n.marks (x b) ^ 2).sum) :=
          Nat.mul_le_mul_left _ (List.sum_le_sum fun n _ => by
            rcases Nat.eq_zero_or_pos (n.marks (x b)) with h0 | h0
            · rw [h0]; simp
            · rw [sq]; exact Nat.le_mul_of_pos_left _ h0)
      _ ≤ (L.map fun n => histWeight D.d n.hist * n.marks (x b) ^ 2).sum :=
          histWeight_mul_sum_type_le D.d L t h false _
      _ ≤ wt (x b) ^ 2 := score_block D A S rots (x b)
  have hsum : (histWeight D.d h : ℚ) * ∑ b, (((T.map fun n => n.marks (x b)).sum : ℕ) : ℚ) ≤
      ∑ b, (wt (x b) : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by exact_mod_cast hblock b
  have hlen : (T.length : ℚ) ≤ numWords t h := by
    exact_mod_cast length_typeNodes_le D A S rots _ t h false
  have hW : (0 : ℚ) < histWeight D.d h := by exact_mod_cast histWeight_pos D.one_le_d h
  have hM : (0 : ℚ) ≤ ∑ b, (((T.map fun n => n.marks (x b)).sum : ℕ) : ℚ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hP : (0 : ℚ) ≤ (q : ℚ) ^ (S - t) := by positivity
  calc (T.length * (q : ℚ) ^ (S - t)) * ∑ b, (((T.map fun n => n.marks (x b)).sum : ℕ) : ℚ)
      ≤ (numWords t h * (q : ℚ) ^ (S - t)) * ∑ b, (((T.map fun n => n.marks (x b)).sum : ℕ) : ℚ) := by
        gcongr
    _ = histC D.d t h * (q : ℚ) ^ (S - t) *
          ((histWeight D.d h : ℚ) * ∑ b, (((T.map fun n => n.marks (x b)).sum : ℕ) : ℚ)) := by
        simp only [histC]
        field_simp
    _ ≤ histC D.d t h * (q : ℚ) ^ (S - t) * ∑ b, (wt (x b) : ℚ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsum
        unfold histC
        positivity
    _ ≤ A * ∑ b, (wt (x b) : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hC hY

end ExplicitMajority
