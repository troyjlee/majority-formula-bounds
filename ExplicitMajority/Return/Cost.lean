import ExplicitMajority.Return.Error
import ExplicitMajority.Ranks.Gates

/-!
# The cost of a returned block

Manuscript, Lemma 9, the cost part. The outputs of a stopped node (`nodeOuts`) are the wires of
its slice for an individual stop (`eval_nodeOuts_indiv`), and the exact sort of the slice for a
sorted stop (`eval_nodeOuts_sorted`): rank `ρ` is Lemma 4's gate `edgeRankFor` on the slice,
relabeled for the costs of the slice's wires.

The cost of a wire is its weighted leaf count `charge c` for natural-number input costs `c`.
With a common cyclic shift `r` of the `q` slots at a depth, the sub-block of digit `j` has total
cost `leaves_j / q` times the block's cost on average over `r` (`sum_mass_subWires`), because
every slot reads every wire of a line once over the `q` shifts. Averaging over all `q^S`
rotation sequences (`sum_rots_cost_le`) bounds the total cost of the return tree by `Σ c` times
the sum over the stopped nodes of `μ · ∏_j (leaves_j/q)^{h_j}` (`wordMult`), with `μ = 1` for an
individual stop and `μ = C₀ L'^γ log²(2L')` for the exact sort of `L'` wires (`nodeCost_sorted_le`).
This bound appears as an explicit sum in the statements: a real-valued definition would need
`noncomputable`. `bestRots` takes the cheapest sequence, as in the manuscript ("enumerate the
`q^s = P` common shift sequences to choose one of minimum total cost"), so the bound holds for
that wiring (`totalCost_bestRots_le`).
-/

namespace ExplicitMajority

open Formula

variable {q : ℕ}

/-! ### The outputs of a stopped node -/

/-- The outputs of a stopped node for the input costs `c`: its wires if it returns its positions
individually; otherwise, for each rank `ρ = 1, …, L'`, Lemma 4's gate for `[ρ ≤ marks]` on the
slice, relabeled for the costs of the slice's wires. -/
def nodeOuts {β : Type*} (c : β → ℕ) (n : RNode q β) : List (Formula β) :=
  if n.sorted then (List.finRange (q ^ n.rem)).map fun i =>
      (edgeRankFor (q ^ n.rem) (i.val + 1) fun k => (n.wires k).charge c).subst n.wires
  else List.ofFn n.wires

/-- **The individual outputs** are the bits of the slice. -/
theorem eval_nodeOuts_indiv {β : Type*} (c : β → ℕ) (n : RNode q β) (hn : n.sorted = false)
    (x : β → Bool) :
    (nodeOuts c n).map (fun f => f.eval x) = List.ofFn fun i => (n.wires i).eval x := by
  simp [nodeOuts, hn, List.map_ofFn, Function.comp_def]

/-- **The sorted outputs are the exact sort of the slice**: output `i` (rank `i + 1`) is a mark
exactly when the slice has at least `i + 1` marks. -/
theorem eval_nodeOuts_sorted {β : Type*} (c : β → ℕ) (n : RNode q β) (hn : n.sorted = true)
    (x : β → Bool) :
    (nodeOuts c n).map (fun f => f.eval x) =
      List.ofFn fun i : Fin (q ^ n.rem) => decide (i.val + 1 ≤ n.marks x) := by
  simp only [nodeOuts, hn, ↓reduceIte, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, eval_subst, eval_edgeRankFor]
  rfl

/-! ### Costs -/

/-- The total cost of the outputs of a node. -/
def nodeCost {β : Type*} (c : β → ℕ) (n : RNode q β) : ℕ :=
  ((nodeOuts c n).map (Formula.charge c)).sum

/-- The total cost of the wires of a node's slice. -/
def nodeMass {β : Type*} (c : β → ℕ) (n : RNode q β) : ℕ := ∑ i, (n.wires i).charge c

/-- The total cost of the wires of a block. -/
def mass {s : ℕ} {β : Type*} (c : β → ℕ) (w : Pos q s → Formula β) : ℕ := ∑ v, (w v).charge c

theorem nodeCost_indiv {β : Type*} (c : β → ℕ) (n : RNode q β) (hn : n.sorted = false) :
    nodeCost c n = nodeMass c n := by
  simp [nodeCost, nodeOuts, hn, List.map_ofFn, List.sum_ofFn, nodeMass]

theorem nodeMass_leafNode {β : Type*} (c : β → ℕ) (t : ℕ) (h : Fin q → ℕ) (b : Bool) (s : ℕ)
    (w : Pos q s → Formula β) : nodeMass c (leafNode t h b s w) = mass c w :=
  Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun _ => rfl

theorem gamma_sub_one_nonneg : (0 : ℝ) ≤ γ - 1 := by
  have := Valiant.gamma_sub_two_pos
  linarith

/-- A sorted node costs at most `C₀ L'^γ log²(2L')` times the cost of its slice, the cost of an
exact sort of `L' = q^rem` wires by Lemma 4's gates. -/
theorem nodeCost_sorted_le {C₀ : ℝ}
    (hC₀ : ∀ (Q θ : ℕ) (c : Fin Q → ℕ), (((edgeRankFor Q θ c).charge c : ℕ) : ℝ) ≤
      C₀ * ((∑ i, c i : ℕ) : ℝ) * ((min θ (Q + 1 - θ) : ℕ) : ℝ) ^ (γ - 1) *
        Real.log (2 * Q) ^ 2)
    (hC₀pos : 0 < C₀) {β : Type*} (c : β → ℕ) (n : RNode q β) (hn : n.sorted = true) :
    (nodeCost c n : ℝ) ≤
      C₀ * ((q ^ n.rem : ℕ) : ℝ) ^ γ * Real.log (2 * ((q ^ n.rem : ℕ) : ℝ)) ^ 2 *
        nodeMass c n := by
  set L := q ^ n.rem
  set c' : Fin L → ℕ := fun k => (n.wires k).charge c
  have hM : ∑ k, c' k = nodeMass c n := rfl
  rcases Nat.eq_zero_or_pos L with hL | hL
  · have hnil : nodeOuts c n = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [nodeOuts, hn, ↓reduceIte, List.length_map, List.length_finRange]
      exact hL
    have h0 : nodeCost c n = 0 := by simp [nodeCost, hnil]
    rw [h0, Nat.cast_zero]
    have := Real.rpow_nonneg (Nat.cast_nonneg L) γ
    positivity
  have hterm : ∀ i : Fin L, ((((edgeRankFor L (i.val + 1) c').subst n.wires).charge c : ℕ) : ℝ) ≤
      C₀ * (nodeMass c n : ℝ) * (L : ℝ) ^ (γ - 1) * Real.log (2 * L) ^ 2 := by
    intro i
    rw [charge_subst]
    refine (hC₀ L (i.val + 1) c').trans ?_
    rw [hM]
    have hmin : ((min (i.val + 1) (L + 1 - (i.val + 1)) : ℕ) : ℝ) ≤ L := by
      have := i.isLt
      exact_mod_cast (Nat.min_le_left _ _).trans (by omega)
    have hrp : ((min (i.val + 1) (L + 1 - (i.val + 1)) : ℕ) : ℝ) ^ (γ - 1) ≤ (L : ℝ) ^ (γ - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hmin gamma_sub_one_nonneg
    have h0 : (0 : ℝ) ≤ C₀ * (nodeMass c n : ℝ) := by positivity
    have hl : (0 : ℝ) ≤ Real.log (2 * L) ^ 2 := sq_nonneg _
    gcongr
  simp only [nodeCost, nodeOuts, hn, ↓reduceIte, List.map_map, Nat.cast_list_sum]
  refine (List.sum_le_length_nsmul _ (C₀ * (nodeMass c n : ℝ) * (L : ℝ) ^ (γ - 1) *
    Real.log (2 * L) ^ 2) ?_).trans ?_
  · intro y hy
    simp only [List.mem_map, List.mem_finRange, true_and, Function.comp_apply] at hy
    obtain ⟨i, rfl⟩ := hy
    exact hterm i
  · rw [List.length_map, List.length_finRange, nsmul_eq_mul]
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hpow : (L : ℝ) ^ γ = (L : ℝ) ^ (γ - 1) * L := by
      rw [← Real.rpow_add_one hLpos.ne']
      congr 1
      ring
    rw [hpow]
    apply le_of_eq
    ring

/-- **The rotation identity.** Over the `q` common shifts, the sub-block of digit `j` costs in
total `leaves_j` times the block. -/
theorem sum_mass_subWires [NeZero q] (D : DigitOp (Fin q)) {s : ℕ} {β : Type*} (c : β → ℕ)
    (w : Pos q (s + 1) → Formula β) (j : Fin q) :
    ∑ a : Fin q, mass c (subWires D a w j) = (D.f j).leaves * mass c w := by
  have hline : ∀ v : Pos q s, ∑ a : Fin q,
      (D.f j).charge (fun b => (w (Fin.cons (b + a) v)).charge c) =
        (D.f j).leaves * ∑ a : Fin q, (w (Fin.cons a v)).charge c := by
    intro v
    rw [← Formula.charge_sum_weights]
    have : (∑ a : Fin q, fun b : Fin q => (w (Fin.cons (b + a) v)).charge c) =
        fun _ => ∑ a : Fin q, (w (Fin.cons a v)).charge c := by
      funext b
      rw [Finset.sum_apply]
      exact Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => rfl
    rw [this, Formula.charge_const_weight, Nat.mul_comm]
  simp only [mass, subWires, charge_subst]
  rw [Finset.sum_comm]
  simp only [hline, ← Finset.mul_sum]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin (s + 1) => Fin q).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- `∏_j (leaves_j/q)^{h_j}`: the averaged multiplier of a word with histogram `h`
(the manuscript's `∏_j m_j^{h_j}`, with `q m_j` the leaves of output `j`). -/
def wordMult (D : DigitOp (Fin q)) (h : Fin q → ℕ) : ℚ :=
  ∏ j, ((D.f j).leaves / q : ℚ) ^ h j

/-- The averaged multiplier of the histogram `h'` relative to the prefix histogram `h`. -/
def relMult (D : DigitOp (Fin q)) (h' h : Fin q → ℕ) : ℚ :=
  ∏ j, ((D.f j).leaves / q : ℚ) ^ (h' j - h j)

theorem relMult_zero (D : DigitOp (Fin q)) (h' : Fin q → ℕ) : relMult D h' 0 = wordMult D h' := by
  simp [relMult, wordMult]

theorem relMult_bump (D : DigitOp (Fin q)) {h' h : Fin q → ℕ} {j : Fin q}
    (hle : ∀ k, bump h j k ≤ h' k) :
    relMult D h' h = ((D.f j).leaves / q : ℚ) * relMult D h' (bump h j) := by
  simp only [relMult, bump]
  rw [prod_update_eq (fun k n => ((D.f k).leaves / q : ℚ) ^ (h' k - n)),
    ← Finset.mul_prod_erase _ (fun k => ((D.f k).leaves / q : ℚ) ^ (h' k - h k))
      (Finset.mem_univ j)]
  have hj : h' j - h j = (h' j - (h j + 1)) + 1 := by
    have := hle j
    simp only [bump, Function.update_self] at this
    omega
  rw [hj, pow_succ]
  ring

theorem hist_le_returnShapes (d : Fin q → ℕ) (A : ℚ) :
    ∀ (s t : ℕ) (h : Fin q → ℕ), ∀ τ ∈ returnShapes d A s t h, ∀ k, h k ≤ τ.2.1 k
  | 0, t, h, τ, hτ, k => by
    simp only [returnShapes, List.mem_singleton] at hτ
    subst hτ
    exact le_rfl
  | s + 1, t, h, τ, hτ, k => by
    rw [returnShapes_succ] at hτ
    cases hst : stopTest d A t (s + 1) h <;> rw [hst] at hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact le_rfl
    · simp only [List.mem_singleton] at hτ
      subst hτ
      exact le_rfl
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hτ
      refine le_trans ?_ (hist_le_returnShapes d A s (t + 1) (bump h j) τ hj k)
      simp only [bump]
      by_cases hk : k = j
      · subst hk
        simp
      · rw [Function.update_of_ne hk]

theorem sum_const_rots {s : ℕ} (x : ℝ) : ∑ _rots : Fin s → Fin q, x = (q : ℝ) ^ s * x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **Averaging over the rotations.** If every node costs at most `μ(shape) · (cost of its
slice)`, then summed over all rotation sequences the outputs of the return tree cost at most
`q^s · Σ_{stopped nodes} relMult · μ · (cost of the block)`. -/
theorem sum_rots_cost_le [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) {β : Type*} (c : β → ℕ)
    (μ : ℕ × (Fin q → ℕ) × Bool × ℕ → ℝ) (hμ0 : ∀ τ, 0 ≤ μ τ)
    (hμ : ∀ n : RNode q β, (nodeCost c n : ℝ) ≤ μ n.shape * nodeMass c n) :
    ∀ (s t : ℕ) (h : Fin q → ℕ) (w : Pos q s → Formula β),
      ∑ rots : Fin s → Fin q, ((((returnNodes D A s rots t h w).map (nodeCost c)).sum : ℕ) : ℝ) ≤
        (q : ℝ) ^ s * ((returnShapes D.d A s t h).map fun τ => (relMult D τ.2.1 h : ℝ) * μ τ).sum *
          mass c w
  | 0, t, h, w => by
    simp only [returnNodes, returnShapes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, sum_const_rots, pow_zero, one_mul]
    have hrel : relMult D h h = 1 := by simp [relMult]
    rw [hrel, Rat.cast_one, one_mul]
    have := hμ (leafNode t h (stopTest D.d A t 0 h == .sort) 0 w)
    rwa [nodeMass_leafNode] at this
  | s + 1, t, h, w => by
    simp only [returnNodes_succ, returnShapes_succ]
    have hrel : relMult D h h = 1 := by simp [relMult]
    cases hst : stopTest D.d A t (s + 1) h
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        sum_const_rots, hrel, Rat.cast_one, one_mul]
      have := hμ (leafNode t h false (s + 1) w)
      rw [nodeMass_leafNode] at this
      have hq : (0 : ℝ) ≤ (q : ℝ) ^ (s + 1) := by positivity
      calc (q : ℝ) ^ (s + 1) * (nodeCost c (leafNode t h false (s + 1) w) : ℝ)
          ≤ (q : ℝ) ^ (s + 1) * (μ (t, h, false, s + 1) * mass c w) :=
            mul_le_mul_of_nonneg_left this hq
        _ = _ := by ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        sum_const_rots, hrel, Rat.cast_one, one_mul]
      have := hμ (leafNode t h true (s + 1) w)
      rw [nodeMass_leafNode] at this
      have hq : (0 : ℝ) ≤ (q : ℝ) ^ (s + 1) := by positivity
      calc (q : ℝ) ^ (s + 1) * (nodeCost c (leafNode t h true (s + 1) w) : ℝ)
          ≤ (q : ℝ) ^ (s + 1) * (μ (t, h, true, s + 1) * mass c w) :=
            mul_le_mul_of_nonneg_left this hq
        _ = _ := by ring
    · simp only [List.map_flatMap, list_sum_flatMap, sum_finRange_map, Nat.cast_sum]
      -- the left side, rotation by rotation and digit by digit
      have hsplit : ∑ rots : Fin (s + 1) → Fin q, ∑ j : Fin q,
            ((((returnNodes D A s (Fin.tail rots) (t + 1) (bump h j)
              (subWires D (rots 0) w j)).map (nodeCost c)).sum : ℕ) : ℝ) =
          ∑ j : Fin q, ∑ a : Fin q, ∑ rest : Fin s → Fin q,
            ((((returnNodes D A s rest (t + 1) (bump h j) (subWires D a w j)).map
              (nodeCost c)).sum : ℕ) : ℝ) := by
        rw [← (Fin.consEquiv fun _ : Fin (s + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
        simp only [consEquiv_pair, Fin.cons_zero, Fin.tail_cons]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
      rw [hsplit]
      -- the right side, digit by digit
      have hright : ((q : ℝ) ^ (s + 1) * ∑ j : Fin q, ((returnShapes D.d A s (t + 1)
            (bump h j)).map fun τ => (relMult D τ.2.1 h : ℝ) * μ τ).sum) * mass c w =
          ∑ j : Fin q, (q : ℝ) ^ s * ((returnShapes D.d A s (t + 1) (bump h j)).map
            fun τ => (relMult D τ.2.1 (bump h j) : ℝ) * μ τ).sum * ((D.f j).leaves * mass c w) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmap : ((returnShapes D.d A s (t + 1) (bump h j)).map
              fun τ => (relMult D τ.2.1 h : ℝ) * μ τ) =
            (returnShapes D.d A s (t + 1) (bump h j)).map
              fun τ => ((D.f j).leaves / q : ℝ) * ((relMult D τ.2.1 (bump h j) : ℝ) * μ τ) := by
          refine List.map_congr_left fun τ hτ => ?_
          rw [relMult_bump D (hist_le_returnShapes D.d A s (t + 1) (bump h j) τ hτ)]
          push_cast
          ring
        rw [hmap, List.sum_map_mul_left]
        have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
        field_simp
        ring
      rw [hright]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ a : Fin q, ∑ rest : Fin s → Fin q,
            ((((returnNodes D A s rest (t + 1) (bump h j) (subWires D a w j)).map
              (nodeCost c)).sum : ℕ) : ℝ)
          ≤ ∑ a : Fin q, (q : ℝ) ^ s * ((returnShapes D.d A s (t + 1) (bump h j)).map
              fun τ => (relMult D τ.2.1 (bump h j) : ℝ) * μ τ).sum *
                mass c (subWires D a w j) :=
            Finset.sum_le_sum fun a _ =>
              sum_rots_cost_le D A c μ hμ0 hμ s (t + 1) (bump h j) (subWires D a w j)
        _ = (q : ℝ) ^ s * ((returnShapes D.d A s (t + 1) (bump h j)).map
              fun τ => (relMult D τ.2.1 (bump h j) : ℝ) * μ τ).sum *
                ((D.f j).leaves * mass c w) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [← Nat.cast_mul, ← sum_mass_subWires D c w j, Nat.cast_sum]

/-! ### The chosen rotations -/

/-- The total cost of all outputs of the return tree of a block of depth `S` with the rotations
`rots`, for the input costs `c`. -/
def totalCost (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ) (c : Pos q S → ℕ) (rots : Fin S → Fin q) :
    ℕ :=
  ((returnNodes D A S rots 0 0 fun u => .var u).map (nodeCost c)).sum

/-- All `q^S` rotation sequences of length `S`. -/
def allRots (q S : ℕ) : List (Fin S → Fin q) :=
  (List.finRange (q ^ S)).map finFunctionFinEquiv.symm

theorem mem_allRots (S : ℕ) (r : Fin S → Fin q) : r ∈ allRots q S :=
  List.mem_map.mpr ⟨finFunctionFinEquiv r, List.mem_finRange _, by simp⟩

/-- **The chosen rotations**: a rotation sequence of least total cost (manuscript: "enumerate the
`q^s = P` common shift sequences to choose one of minimum total cost"). -/
def bestRots [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ) (c : Pos q S → ℕ) :
    Fin S → Fin q :=
  match (allRots q S).argmin (totalCost D A S c) with
  | some r => r
  | none => fun _ => 0

theorem totalCost_bestRots_le_of [NeZero q] (D : DigitOp (Fin q)) (A : ℚ) (S : ℕ)
    (c : Pos q S → ℕ) (r : Fin S → Fin q) :
    totalCost D A S c (bestRots D A S c) ≤ totalCost D A S c r := by
  unfold bestRots
  split
  · rename_i r₀ hr₀
    exact List.le_of_mem_argmin (mem_allRots S r) hr₀
  · rename_i hnone
    rw [List.argmin_eq_none] at hnone
    exact absurd (hnone ▸ mem_allRots S r) List.not_mem_nil

theorem mass_var {S : ℕ} (c : Pos q S → ℕ) : mass c (fun u => Formula.var u) = ∑ u, c u := rfl

/-- **The total weighted leaf cost of a returned block.** For the rotations `bestRots`, all
outputs of the return tree together cost at most `Σ_c` times the sum over the stopped nodes of
`∏_j (leaves_j/q)^{h_j}`, times `C₀ L'^γ log²(2L')` for a sorted node (`L' = q^rem`); `C₀` is the
absolute constant of Lemma 4's cost bound. -/
theorem totalCost_bestRots_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] (D : DigitOp (Fin q))
    (A : ℚ) (S : ℕ) (c : Pos q S → ℕ),
    (totalCost D A S c (bestRots D A S c) : ℝ) ≤
      ((returnShapes D.d A S 0 0).map fun τ => (wordMult D τ.2.1 : ℝ) *
        if τ.2.2.1 then C₀ * ((q ^ τ.2.2.2 : ℕ) : ℝ) ^ γ *
          Real.log (2 * ((q ^ τ.2.2.2 : ℕ) : ℝ)) ^ 2 else 1).sum * ∑ u, (c u : ℝ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := charge_edgeRankFor_le
  refine ⟨C₀, hC₀pos, fun {q} _ D A S c => ?_⟩
  set μ : ℕ × (Fin q → ℕ) × Bool × ℕ → ℝ := fun τ => if τ.2.2.1 then C₀ *
    ((q ^ τ.2.2.2 : ℕ) : ℝ) ^ γ * Real.log (2 * ((q ^ τ.2.2.2 : ℕ) : ℝ)) ^ 2 else 1
  have hμ0 : ∀ τ, 0 ≤ μ τ := by
    intro τ
    simp only [μ]
    split_ifs
    · have := Real.rpow_nonneg (Nat.cast_nonneg (q ^ τ.2.2.2)) γ
      positivity
    · exact zero_le_one
  have hμ : ∀ n : RNode q (Pos q S), (nodeCost c n : ℝ) ≤ μ n.shape * nodeMass c n := by
    intro n
    cases hn : n.sorted
    · simp only [μ, RNode.shape, hn, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [nodeCost_indiv c n hn]
    · simp only [μ, RNode.shape, hn, ↓reduceIte]
      exact nodeCost_sorted_le hC₀ hC₀pos c n hn
  have hsum := sum_rots_cost_le D A c μ hμ0 hμ S 0 0 fun u => .var u
  rw [mass_var] at hsum
  simp only [relMult_zero] at hsum
  have hmin : (q : ℝ) ^ S * (totalCost D A S c (bestRots D A S c) : ℝ) ≤
      ∑ rots : Fin S → Fin q, (totalCost D A S c rots : ℝ) := by
    rw [← sum_const_rots]
    exact Finset.sum_le_sum fun r _ => by exact_mod_cast totalCost_bestRots_le_of D A S c r
  have hq : (0 : ℝ) < (q : ℝ) ^ S := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have h1 : (q : ℝ) ^ S * (totalCost D A S c (bestRots D A S c) : ℝ) ≤
      (q : ℝ) ^ S * (((returnShapes D.d A S 0 0).map fun τ => (wordMult D τ.2.1 : ℝ) * μ τ).sum *
        ∑ u, (c u : ℝ)) := by
    refine hmin.trans (le_of_le_of_eq hsum ?_)
    push_cast
    ring
  exact le_of_mul_le_mul_left h1 hq

end ExplicitMajority
