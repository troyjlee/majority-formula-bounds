# Explicit monotone formulas for majority (Lean 4)

Lean companion to the manuscript `explicit-majority-formulas.tex` (Troy Lee). The manuscript
gives a deterministic polynomial-time algorithm that prints, for every `n` and every threshold
`1 ≤ k ≤ n`, a monotone formula with fan-in-two AND and OR gates computing `[x₁ + ⋯ + xₙ ≥ k]`
with `n^(α+o(1))` variable leaves, where `12.604366847215935 < α < 12.604366847215936`.

The manuscript’s polynomial-time construction is **partially formalized**.
The [threshold size bound](Ranks/EdgeRank.lean) at Valiant’s exponent and the
[bounded-size threshold gates](Ranks/Gates.lean) are unconditional. The
[explicit construction guide](EXPLICIT.md) tracks the
[current assembly theorem](Round/Assembly.lean), including its four hypotheses,
and the bit-level printer. The general reduction below is also available separately.
Section and lemma numbers refer to the manuscript. The formalization plan,
manuscript and numerical search scripts are maintained separately.

The original 50 Lean files came from the project
`explicit-majority-formulas` at commit
`51d729b070362bd6ba4802895d814496925a6714`.
See [the module index](../ExplicitMajority.lean) and
[the axiom checks](../ExplicitMajorityChecks.lean).

## Milestone 1 (the plan's "First milestone")

| Result | Lean | File |
|---|---|---|
| Substitution: `charge w (subst σ f) = charge (fun i => charge w (σ i)) f`, every occurrence counted | `Formula.charge_subst` | `Formula/Basic.lean` |
| Constant simplification keeps the function, does not increase weighted leaves, and returns a constant or a formula without constant leaves, with at most `2s + 1` nodes for `s` variable leaves | `Formula.eval_simplify`, `Formula.charge_simplify_le`, `Formula.normal_simplify`, `Formula.size_le_of_normal` | `Formula/Simplify.lean` |
| An exact builder of exponential size for every threshold | `naiveBuilder_correct`, `naiveBuilder_leaves_lt` | `Threshold.lean` |
| Friedman's third rank from a trifferent ternary labelling: correct, with `n ℓ` leaves | `eval_ternaryThirdRank`, `leaves_ternaryThirdRank` | `Ranks/ThirdRank.lean` |
| The third rank of eight inputs (points of `𝔽₃²`, forms `x, y, x+y, x−y`): correct on every input, 32 leaves | `rank3of8_correct`, `rank3of8_leaves` | `Ranks/ThirdRank.lean` |
| The raw cap identity of the lemma "Cap trees" (equation (rawcap)) | `cap_rank_iff`, `eval_rawCap` | `Ranks/RawCap.lean` |

## The conditional global theorem (the plan's "Global proof", item 1)

This is the manuscript's proof of Theorem 1 (§5.7). The one-round lemma (Lemma 10), the
initialization (Lemma 11) and the readout enter as explicit hypotheses, `Construction.Sound`
and `Construction.CostBound`. The parameters satisfy `B ≥ 2`, `d ≥ 1` and `P₀ ≥ 1`;
`t_* = rounds n` is the least `t` with `n ≤ P₀ B^t`, and `C₀ = P₀ B^{t_*}`. The more specialized
[assembly](Round/Assembly.lean) uses the proved [initialization](Init/Wiring.lean)
and [reader](Global/ReaderCost.lean) under a common spectral hypothesis.
The one-round lemma is still open.

| Result | Lean | File |
|---|---|---|
| Equation (sign): `#ones = #high + (u − w)` | `Global.weight_eq_highCount_add_signedDiff` | `Global/Signed.lean` |
| Monotone extension from the two critical layers, and the padding that gives the threshold | `Global.eval_eq_decide_of_critical`, `Global.eval_subst_padSubst` | `Global/Padding.lean` |
| Correctness: a construction meeting the hypotheses gives a correct builder | `Global.Construction.correct` | `Global/Construction.lean` |
| Size: `leaves ≤ ρ(final layout) · (B d μ)^{t_*} · κ₀ C₀`, with `d^{t_*} B^{t_*}` final baselines | `Global.Construction.leaves_build_le`, `Global.Construction.baselines_finalLay` | `Global/Construction.lean` |
| Appendix D's density readout, with Lemma 8's reader as a hypothesis (an exact majority meets the reader interface) | `Global.densityReadout_accept`, `Global.densityReadout_reject`, `Global.densityReadout_cost`, `Global.isDensityReader_naive` | `Global/Readout.lean` |
| The size bound with the density readout, showing both appearances of `d` | `Global.Construction.leaves_build_le_of_density` | `Global/Readout.lean` |
| The hypotheses can be met: a copy construction of exponential size | `Global.copyConstruction_sound`, `Global.copyConstruction_costBound`, `Global.copyConstruction_correct` | `Global/CopyExample.lean` |

## Local ranks, Lemmas 3–4 (the plan's work package "Local ranks and their costs", first half)

These are the manuscript's §3.2 "Formulas for ranks near the ends", Lemmas 3 and 4. `γ` is
Valiant's exponent `2 + log 2 / log (√5 − 1) = 5.2705…`, with absolute constants
in bounds of the form `∃ C > 0, ∀ …`.

| Result | Lean | File |
|---|---|---|
| Lemma 3 (amplification): from a random formula with at most `s` leaves and gap `δ` between the inputs to accept and those to reject, a fixed formula correct on `N` given inputs with `O(s δ^(−(γ−2)) (1 + log N)²)` leaves | `amplify` | `Ranks/Amplify.lean` |
| Lemma 4, edge ranks: `[θ ≤ \|x\|]` on `Q` bits with `O(Q h^(γ−1) log²(2Q))` leaves, `h = min θ (Q + 1 − θ)` | `exists_edgeRank` | `Ranks/EdgeRank.lean` |
| Lemma 4, any threshold: `O(Q^γ)` leaves | `exists_threshold_le_pow` | `Ranks/EdgeRank.lean` |
| Lemma 4, signed ranks: `[t ≤ min(u, K) − min(w, K)]` on two columns (`u` low ones, `w` high zeros), `1 − K ≤ t ≤ K ≤ Q`, with `O(Q K^(γ−1) log²(2Q))` leaves | `exists_signedRank` | `Ranks/SignedRank.lean` |
| The deterministic search: enumerates formulas by size and returns one computing the given function, with at most as many leaves as any formula computing it | `eval_smallestFormula`, `leaves_smallestFormula_le` | `Ranks/Search.lean` |
| The gates as computable formulas: a threshold with `O(Q^γ)` leaves, and for input costs `c` of total `S` (choosing cyclic relabelings) a threshold costing `O(S h^(γ−1) log²(2Q))` and `O(S Q^(γ−1))`, and a signed rank costing `O(S K^(γ−1) log²(2Q))` | `eval_thresholdGate`, `leaves_thresholdGate_le`, `eval_edgeRankFor`, `charge_edgeRankFor_le`, `charge_edgeRankFor_le_pow`, `eval_signedRankFor`, `charge_signedRankFor_le` | `Ranks/Gates.lean` |

[SearchCount](Ranks/SearchCount.lean) counts candidates, including failed budgets.
[SearchGates](Ranks/SearchGates.lean) bounds the resulting truth-table work by
`n^ε` eventually for each `ε > 0` and every local arity bounded by a fixed power
of `B`. Machine costs for enumeration and storage remain open.

## Local ranks, Lemma 5: cap trees (the work package's second half)

This is the manuscript's §3.2 Lemma 5 (Cap trees), which completes the work package "Local ranks
and their costs". A column is organized as a binary tree whose leaves are its raw slots
(`SlotTree`). Each node passes up the first `K` positions of the sorted list of its subtree, marks
first, and emits the rest as one sorted list. The marks are the ones on the low side and the zeros
on the high side. Every output formula reads the raw slots directly: output `h` of a node is
equation (rawcap), the AND of three of Lemma 4's relabeled edge ranks, one on the node's slots and
one on each child's.

| Result | Lean | File |
|---|---|---|
| What a node keeps: the first `K` positions of the sorted list of its raw subtree. The root's list and the emitted lists together hold every mark | `capPass_eq_take`, `count_capPass_add_capEmits` | `Ranks/CapTree.lean` |
| Equation (rawcap): for `1 ≤ h ≤ 2K`, the formula on the raw slots gives output `h` of the merge, which is `[min(a₁, K) + min(a₂, K) ≥ h]`; every formula of the cap tree is such a gate. The high side by duality, at the same cost | `eval_capGate`, `getD_capMerge`, `mem_capTree`, `eval_capGate_dual`, `charge_capTreeHigh` | `Ranks/CapTree.lean` |
| The cost of all retained and emitted outputs of all nodes: at most `C K^γ · height · log²(2Q) · S` for input costs of total `S`. The balanced tree has height at most `d` when `Q ≤ 2^d`, which gives the multiplier `K^γ T^{O(1)}` | `charge_capTree_le`, `height_balancedTree_le`, `charge_capTree_balanced_le` | `Ranks/CapTree.lean` |
| The capped comparison of two columns: entry `h` computes `[h ≤ min(u, K) − min(w, K)]`, `1 − K ≤ h ≤ K`, directly on the raw columns and costs `O(S K^(γ−1) log²(2Q))`, for every cap `K`. The entries conserve ones, and the root of a balanced cap tree keeps `min(u, K)` marks | `eval_cappedComparison`, `charge_cappedComparison_le`, `count_cappedComparison`, `count_capPass_balancedTree` | `Ranks/CapTree.lean` |

## Finite digit operations (the plan's work package)

These are the manuscript's §8.2 (equation (digit)), §8.3 "Small rank formulas" and §8.4 "The
finite operations". The constructors are proved sound once, and the choices of
`verify_two_stop_ranks.py` are exported as witnesses: ternary labels, the cell trees of the
diagram formulas (`Digits/CellTrees.lean`, including the extra rank-seven formula) and the
groups of each diagram. Each witness is checked in Lean, and the leaf counts are computed there.

| Result | Lean | File |
|---|---|---|
| The constructors: the two-group split, duality for the upper ranks, and diagram formulas from the cells `[#{s : a_s ≥ j} ≥ i]` with a cell tree checked on every diagram | `isRankFam_splitSum`, `isRankFam_symFam`, `eval_diagram_of_check` | `Digits/RankFamily.lean`, `Digits/Diagram.lean` |
| The witnesses: the six and sixteen ternary labels are trifferent, the 14-leaf five-input third rank is correct, and each cell tree passes its check (`check_t84_7` is the extra rank-seven formula; there is one `check_…` per tree) | `trifferent_sixLabels`, `trifferent_kurzLabels`, `eval_third5`, `check_t84_7` | `Digits/SmallRanks.lean` |
| Formulas for every rank of 16, 32 and 64 inputs (the families cover the ten input sizes the construction reaches: 1–6, 8, 16, 32, 64), with the manuscript's leaf counts `S_8`, `S_16`, `S_32` and `S_64(k')` for `k' ≤ 5` | `isRankFam_rank16`, `isRankFam_rank32`, `isRankFam_rank64`, `leaves_rank8`, `leaves_rank16`, `leaves_rank32`, `leaves_rank64` | `Digits/SmallRanks.lean` |
| Digit operations (equation (digit)): the interface `DigitOp` (one output per input slot), its high side by duality, and the exact sorts for `q = 2, 4` with costs `(m_j) = (1, 1)` and `(1, 2, 2, 1)` | `DigitOp.dual_conserve`, `DigitOp.dual_square`, `leaves_digit2`, `leaves_digit4` | `Digits/Digit.lean` |
| The 64-output operation on two halves of 32 inputs: the outputs depend only on the two half-counts; every band holds as many marks as in a sorted word; conservation and equation (digit) hold on every input; the leaf counts `(64 m_j)` total 966 032 | `eval_digit64`, `bandBits_count`, `count_digit64`, `square_digit64`, `leaves_digit64`, `sum_leaves_digit64` | `Digits/Digit.lean` |

The finite facts are checked by evaluation in the kernel (`decide +kernel`):
- the cell trees against every nonincreasing list of column heights;
- the 64 outputs against all `33 × 33` pairs of half-counts.

No `native_decide` is used.

## Returning ranks, Lemma 9 (the plan's work package)

This is the manuscript's §8.2 "Two stopping rules" with Lemma 9 (Cost and error of a returned
block), proved for an abstract digit operation on `q` slots and then for the verified 64-output
operation. A block of `P = q^S` positions is processed one coordinate at a time, with one common
cyclic shift of the slots per depth. The two stopping tests on the histogram `h` of a prefix,
with `C_h = N_h / d_h` and a cutoff `A ≥ 1`, are:
- if `C_h L' ≤ A`, return the suffix positions individually;
- otherwise, if `C_h ≥ A`, sort the suffix exactly;
- otherwise continue.

The same wiring gives the error bound and the cost bound.

| Result | Lean | File |
|---|---|---|
| Histograms: `N_h ∏_j h_j! = t!`, and the multinomial bound `N_h ∏_j ψ_j^{h_j} ≤ (Σ_j ψ_j)^t` | `numWords_mul_prod_factorial`, `numWords_mul_prod_pow_le` | `Return/Histogram.lean` |
| One coordinate step conserves the marks and satisfies the weighted-square bound; the moment inequality composes over the whole return tree for every rotation sequence; the node shapes depend on neither the input nor the rotations (the formulas do depend on the rotations) | `sum_wt_subWires`, `sum_d_sq_wt_subWires_le`, `score_returnNodes`, `shape_returnNodes` | `Return/Tree.lean` |
| The stopping tests: `C_h L' ≤ A` at an individual stop, `C_h ≤ max(1, t) A` at a sorted stop, for a cutoff `A ≥ 1` (for `t > 0` its parent continued; a sorted root has `A = C_h = 1`), at most `N_h` stops for each depth and histogram | `histC_mul_le_of_indiv`, `histC_le_of_sorted`, `count_returnNodes_le` | `Return/Tree.lean` |
| The error per output type (a rank band `[ρ, 2ρ)` of sorted outputs, or the individual outputs): positions per block × marks over all blocks `≤ max(1, t) A Σ_b \|x_b\|²`, resp. `≤ A Σ_b \|x_b\|²`. The band estimate `bandMarks_le` covers one band `[ρ, 2ρ)` | `error_band`, `error_indiv` | `Return/Error.lean` |
| The outputs are the bits of the slice or its exact sort (by Lemma 4's gates). With the common rotations of least total cost, all outputs together cost at most `Σ c` times `Σ_{stops} μ ∏_j (leaves_j / q)^{h_j}`, with `μ = 1` or `C₀ L'^γ log²(2L')` | `eval_nodeOuts_indiv`, `eval_nodeOuts_sorted`, `totalCost_bestRots_le` | `Return/Cost.lean` |
| The price: under the pressure inequalities for `β, ω ≥ 0`, the multiplier of this bound (the sum over the stops, the factor before `Σ c`) is at most `2 (S+1)^{q+1} max(1, C₀ log²(2P) P^γ A^{-β}, (q d_max P / A)^ω)`, so the total cost is at most that times `Σ c`; `2 (S+1)^{q+1}` counts the cost groups (depth, histogram, kind), not rank bands | `retBound_le_price` | `Return/Price.lean` |
| The 64-output operation on `Fin 64`, with its leaf counts | `leaves_digit64Fin`, `error_band_digit64`, `error_indiv_digit64`, `totalCost_bestRots_le_digit64` | `Return/Instance.lean` |

[Mixed block moments](Pool/Blocks.lean) now give the uncentered
second-moment bound for a family of blocks with a supplied mean bound.
[`Pool.Block.product_bound`](Pool/Product.lean) applies it to both stopping
rules. It remains to prove the mean bound and the layout factor `M₀/P`
for the transposed lists emitted by each pass.

[ReturnCost](Schedule/ReturnCost.lean) now discharges the numerical pressure
hypotheses for all three digit sizes using the actual weights and costs.

## Permuting rows, Lemma 6: the row mixer (the plan's work package)

This is the manuscript's §3.3 Lemma 6 (Row mixer) with equation (walk-block), and the
inverse-walk factorization used in §9.2. As the plan asks, it is proved **conditionally on the
graph provider**: three permutations `σ : Fin 3 → Equiv.Perm (Fin w)`, color `c` matching left
column `j` to right column `σ c j`, whose bipartite adjacency map has norm at most `2√2` on vectors
of sum zero (`Spectral σ`, in squared form). Cubic bipartite Ramanujan multigraphs have this
property (Marcus–Spielman–Srivastava; Cohen constructs them in polynomial time). Their construction
is a separate work package, and so is the running time. For `w ≤ 1` every `σ` qualifies.
[Certificate](Mixer/Certificate.lean) gives an exact rational decision procedure
for `Spectral σ` at any supplied width.

Row `i` of a band whose rows are written with `s` binary digits is permuted by the walk that starts
on the left after the virtual color `0` and, for each digit `e` from the most significant, takes
the edge of color `c + 1 + e mod 3` (`rowPerm σ s i`). Marks are given column by column, as the rows
`[lo j, lo j + len j)`. They are *anchored* when every nonempty interval starts at a common `b`, or
every nonempty interval ends at `b`. `J = Σ_j len j` counts the marks, and the counts `y_k` of the
marks arriving in column `k` have mean `J / w`.

| Result | Lean | File |
|---|---|---|
| The rows of an aligned block share their prefix walk; the suffix depends on the prefix only through its last color. The inverse-walk factorization `P_{αβ}⁻¹ = Π_α ∘ Π'_{β, s(α)}`, with `s(α) : Fin 3` | `rowPerm_factor`, `rowPerm_symm_factor` | `Mixer/Walk.lean` |
| The nonbacktracking recurrence: `S_1 = M`, `S_2 = M² − 3I`, `S_{h+3} = M S_{h+2} − 2 S_{h+1}`, and `E_{h+1}^c = S_{h+1} − E_h^c M_c` (`S_h` sums all walks of length `h` without immediate reversals, `E_h^c` those whose first color is not `c`) | `nbOp_one`, `nbOp_two`, `nbOp_rec`, `suffixOp_succ_eq` | `Mixer/Nonbacktracking.lean` |
| The nonbacktracking estimate `‖S_h‖ ≤ (3/2)(h+1)2^{h/2}` on centered vectors (Alon–Benjamini–Lubetzky–Sodin), and `‖E_h^c‖ ≤ 6(h+1)2^{h/2}` | `nbOp_norm_le`, `suffixOp_norm_le` | `Mixer/Nonbacktracking.lean` |
| Equation (walk-block), squared: for every aligned block of `2^h` rows and every `f` of sum zero, the block sum of the row permutations has `‖·f‖² ≤ 36 (h+1)² 2^h ‖f‖²`; the same for the inverse permutations | `walk_block`, `walk_block_inv` | `Mixer/Block.lean` |
| From blocks to intervals, for any row permutations whose aligned blocks satisfy the squared bound `κ 2^h` for every `h ≤ t`: if every interval has length at most `2^t` and each length class `[2^g, 2^{g+1})` lies in one window of `2^{g+1}` rows, `Σ_k (y_k − J/w)² ≤ 4κ (t+1)³ J` | `interval_bound`, `sum_mixCount` | `Mixer/Interval.lean` |
| **Lemma 6**: for anchored marks with lengths at most `2^t`, `t ≤ s`, `Σ_k (y_k − J/w)² ≤ 144 (t+1)^5 J`, for every `w`; the same for the inverse permutations; for a band of height `p`, `s = ⌈log₂ p⌉` | `mixer`, `mixer_inv`, `mixer_band` | `Mixer/RowMixer.lean` |
| The restriction to disjoint aligned nodes of `2^t` rows: the bound holds in each node with the node's marks, and the node-wise squared norms add up to at most `144 (t+1)^5 J`; also for the inverse permutations | `mixer_node`, `mixer_nodes`, `mixer_node_inv`, `mixer_nodes_inv` | `Mixer/RowMixer.lean` |
| The manuscript's form: one absolute `C` with `Σ_k (y_k − J/w)² ≤ C log(2p)^5 J`, i.e. `‖y − ȳ1‖₂ = O(log^{5/2}(2p) √J)`, independent of `w` | `mixer_log` | `Mixer/RowMixer.lean` |

Departures from the manuscript's proof:
- The nonbacktracking estimate comes from a conserved energy of the recurrence (`energy_bound`),
  not from Chebyshev polynomials. The bound `(3/2)(h+1)2^{h/2}` is the same.
- Each interval is cut by a two-sided greedy into aligned dyadic blocks (`cutBlocks`), at most two
  per scale. Cauchy–Schwarz is applied with equal weights, which makes the constant `144 (t+1)^5`
  explicit.

The [charged pool lemma](Pool/Estimate.lean) and the
[two-resolution estimates](Pool/Groups.lean) apply the mixer to general
collections of sorted lists. Constructing the spectral graphs and bounding
the time of their construction remain open.

## Central and side routing, part 1: the exact operations (the plan's work package)

The results here cover the exact operations of manuscript §§6–7.
Part 2 proves the signed induction, and part 3 applies it to the pooled
opening and the integer schedule.

| Result | Lean | File |
|---|---|---|
| Private and shared caps (§7.1): each source's private cap tree (cap `K_s ≥ L`) passes its first `L` positions to the shared cap-`L` tree and keeps the rest as a permanent tail; every shared subtree keeps the first `L` positions of the sorted raw union of its sources (so the final signed comparison sees `min(raw, L)` on each sign); every output of a shared node, retained or emitted, is Lemma 5's (rawcap) gate with cap `L` on the raw source blocks; the shared root, the shared excesses, the tails and the private excesses hold every mark | `sharedPass_eq_take`, `count_sharedPass`, `getD_sharedMerge`, `eval_shared_capGate`, `count_shared_conserve` | `Routing/Caps.lean` |
| Cap trees with a cap at every node, never increasing toward the root (`CapsMono`: every internal node's cap is at least `1` and at most the cap of each child that is an internal node; the general operation, Lemma 5 being the constant case; not §7.1's handoff): every subtree passes up the first `passCap` positions (its root's cap, `1` for a slot) of the sorted list of its raw slots; for any caps, the root and all excesses hold every mark; retained outputs read the raw union; every output is (rawcap) with the children's caps, each child tested against the other's cap | `vcapPass_eq_take`, `count_vcapPass_add_vcapEmits`, `getD_vcapMerge_raw`, `eval_vcapGate`, `vcapPass_const` | `Routing/NodeCaps.lean` |
| Paired cancellations (§7.1): comparing the main low outputs with the companion's high outputs by AND/OR, and the opposite pairing, conserves ones and leaves exactly `\|A + F\|` marks, of signed sum `A + F`; rank `i + 1` is a low survivor of the first pairing exactly when `F⁻ ≤ i < A⁺` and a high survivor exactly when `A⁺ ≤ i < F⁻`; above the companion's cap only the main ranks survive | `pair_conserves`, `pairing_survivors`, `pairing_signed`, `pairing1_low_iff`, `pairing1_high_iff`, `pairing_above_cap` | `Routing/Pairing.lean` |
| Ranks forwarded, waiting and returned (§7.1): the outputs, listed by rank, are split at the fixed positions `W ≤ V`; the pieces concatenate back to the outputs in order and hold all their marks and positions; on a sorted list each piece is sorted; on the survivors of a paired comparison each piece holds the survivors at the intersected ranks | `route_append`, `count_route`, `length_route`, `route_markRun`, `route_intervalList`, `route_pairLow`, `route_pairHigh` | `Routing/Ordered.lean`, `Routing/Pairing.lean` |
| Cyclic deals and the lane order (§7.1–7.2): residue `t` receives `y / g + [t < y % g]` marks as a sorted list; the counts decrease with `t`, differ by at most one, and for nested prefixes the extreme counts differ by at most `(y − y')/g + 2`; the actual bits decrease along the residue on both signs (residues reversed on the high side); identical monotone wiring preserves the lane order, so lane counts differ by at most the corner distance | `dealMarks_eq`, `sum_dealMarks`, `lt_dealMarks_iff`, `dealMarks_spread`, `dealMarks_extreme`, `dealBit_antitone`, `lane_order`, `corner_bound` | `Routing/Ordered.lean` |
| Transfers (§6.2): by monotonicity and conservation, the marks past the cutoffs of a reference profile are at most the input's marks outside the profile; a subtree with at most `K` marks emits none; with the fine columns as subtrees of the cap tree and any reference profile with at most `K` marks per fine column fixed in advance, the marks of every input past the reference cutoffs (root and emitted lists) number at most `Σ_c (y_c − z_c)^+` | `excess_le_of_mono`, `capCount_excess_le`, `count_capEmits_eq_zero`, `transfer_excess` | `Routing/Transfer.lean` |
| Two resolutions (§6.1): rows `ρ = t 2^η + e` permuted by `π_e π'_t`; aligned block sums have squared bound `1296 (τ+1)^4 2^g`; intermediate columns `Σ (y − J/w)² ≤ 5184 (τ+1)^7 J`; a fine lane gets the row mixer's bound `144 (τ'+1)^5 J_e`; grouping `f` columns multiplies the squared deviation by at most `f` | `twoRes_block`, `twoRes_intermediate`, `laneCount_eq`, `twoRes_lane`, `group_sq_le` | `Routing/TwoRes.lean` |
| The exact inequalities: the signed tail of the first comparison (§6.2), the spill of the first prefix (§9.2), the tails from second and third moments above twice the mean, `(x − h)^+ ≤ x²/(4h)`, bounded windows turn second moments into third, clipping is 1-Lipschitz, Cauchy–Schwarz over columns | `signed_tail_le`, `spill_le`, `tail_le_sq`, `pos_sub_le_sq`, `tail_le_cube`, `sum_abs_cube_le`, `clip_lipschitz`, `sum_abs_le_sqrt` | `Routing/Estimates.lean` |

Not covered here: see part 2 below for what it adds, and what is still open.

## Central and side routing, part 2: the signed induction with explicit losses (the plan's work package)

This part proves the signed-error induction of §7.3 (Lemma "Signed induction") with **explicit loss
factors** in place of the manuscript's `≲` (losses `T^{O(m²)}`), for unpaired, split and paired
passes at full lane width, with the waiting strips and the final pass where every strip rejoins;
the special sources' deviation estimate and their third moment (§7.3, §7.5); and the exponent
identities of §5.4 that it uses. The model and its hypotheses are explained in the overview of
`Routing/Induction.lean`.

| Result | Lean | File |
|---|---|---|
| The exponents (§5.4): from (eq:widths), the closed form `2^{i−2} u_i = v − Σ_{2≤k<i} 2^{k−2}(δ_k + c)`, `u_{m+1} = 0` and `u_m = c`, `u_i ≥ 0`, gaps `u_i − u_{i+1} ≥ c`, `l_i = u_i + δ_i + c`, (eq:moment) `x_i + l_i = b + u_i`, `(x_i + b + u_i)/2 = b + u_{i+1}` for `1 ≤ i ≤ m` and `l_1 = a`; at a split pass `w_{j+1} − t_j ≥ 16c`, the main forward cut exceeds the signed-mean scale by `17c` and `u_{j+2} + e_j ≤ u_{j+1}`; the table's numerator `1 − Σ 2^{i−2} δ_i/v = .13559352` and `s_0 = .02500121` | `widths_closed`, `widths_last`, `widths_nonneg`, `widths_gap`, `cap_exponent`, `widths_moment`, `split_gap`, `split_main_gap`, `schedule_numerator` | `Routing/Exponents.lean` |
| One pass at the column level (§7.1, §7.3): `survAbove A F z` counts the actual comparator outputs of the two pairings at ranks above `z` (an unpaired pass is `F = 0`, all survivors `\|A + F\|`), and part 1's forwarded, waiting and permanent pieces are its differences at `0, W, V`; with private caps `≥ L ≥ 1` the comparison sees `min(raw, L)` and exactly `raw − min(raw, L)` marks are permanent; for caps above the references, survivors `≤ 2√(Nσ) + N\|μ_A + μ_F\|` (`N(μ_A + μ_F)` the signed total for the raw means); survivors beyond `z ≥ 2\|μ_A\|, 2\|μ_F\|` at most `σ/z`; excess `≤ σ_main/(2L) + σ_comp/(2K)` for caps above twice the references; signed survivors plus signed excess carry the signed total; a band `[z, 2z)` has `z · marks ≤ 2σ + (z₀+1) Σ survivors`; in band positions each survivor family is an interval holding exactly its survivors in the band, and the four families' endpoint deviations from reference families are at most `3(\|A − a₀\| + \|F − f₀\|)` | `survAbove_eq`, `survAbove_zero`, `route_survivors`, `shared_excess`, `pass_survivors_le`, `pass_tail_le`, `pass_excess_le`, `pass_signed_eq`, `pass_band_le`, `mean_signed_eq`, `family_interval`, `bandDev_le` | `Routing/Pass.lean` |
| Arrivals from mixed sources (§7.3, §7.5): Cauchy–Schwarz over bands; a fully marked common prefix gives every column the same count, a family inside a window of `n` rows at most `n` per column, counts add over intervals and over groups of columns; the **deviation mixer** `Σ (y − ȳ)² ≤ 288 (t+1)^5 Σ_j \|ℓ_j − p\|` for intervals `[0, ℓ_j)` and any reference `p`, and `576 (t+1)^5 (Σ\|hi_j − q\| + Σ\|lo_j − p\|)` for intervals `[lo_j, hi_j)`; centering across lanes splits exactly into within-lane and between-lane parts, the latter at most `#lanes · Δ²/N` when lane totals differ by at most `Δ`; the **third moment** `Σ \|y − ȳ\|³ ≤ 1152 (t+1)^7 Σ_j (ℓ_j − p)²`; the arrivals of one lane from `no` ordinary and `ns` special bands: `≤ (no+ns) 576 (t+1)^5 (J + Dev)` | `sum_var_le`, `mixCount_full`, `mixCount_le_window`, `mixCount_add`, `mixCount_sum_groups`, `deviation_mixer`, `interval_mixer`, `lane_var_eq`, `lane_between_le`, `deviation_cube`, `arrivals_var_le` | `Routing/Mixed.lean` |
| **Lemma "Signed induction"** (§7.3), for the passes of a round modeled at the column level (`Passes`), under `Arrivals` (the accounting of the mixing and the mixer estimate per pass), `FirstPass` (Corollary "Pooled counts" and the drift), `Relations` (the scales, slack `ρ`) and `Dominated` (caps and forward cuts dominate `Λ^i`), with any `Λ ≥ loss κ ρ β y₁ v₁ g₀`: for `1 ≤ i ≤ m`, arriving marks `≤ 2Λ^i a_i`, squared deviations `≤ K Λ^i a_i` (`K = lossK κ ρ β`), signed total `≤ Λ^i a_{i+1}`, the waiting strip leaving pass `i < m` `≤ Λ^{i+1} a_{i+2}`, permanent marks of passes `1, …, i` `≤ Λ^{i+1} E`, the paired estimates `Σ((A−μ_A)² + (F−μ_F)²) ≤ 2KΛ^i a_i` and `Σ(\|A−μ_A\| + \|F−μ_F\| + 1) + \|signed\| ≤ 4ρKΛ^i a_{i+1}`; the final pass: all permanent marks `≤ Λ^{m+1} E`; (eq:band) at unpaired passes `z E_{i,z} ≤ 14ρ²KΛ^{2i} a_i`, and at any pass (paired included) for bands starting above the allowance threshold `2Λ^i(a_{i+1} + aF_{i−1})/N_i` (by the invariant at least twice both signed means) `z E_{i,z} ≤ 2KΛ^i a_i`; the special sources' endpoint deviations (four families sliced to one band, references within `1` of the raw means) are at most `6 dev`; signed conservation across the passes | `Passes.signed_induction`, `Passes.permanent_le`, `Passes.band_le`, `Passes.band_le_above`, `Passes.special_dev_le`, `Passes.signed_telescope` | `Routing/Induction.lean` |
| The scales and the explicit loss model (§5.4): if every scale is a power of `D` up to a factor two and the exponents satisfy the linear relations `ExpRelations`, `ExpDominated`, then `Relations` holds with `ρ = 4`, and `Dominated` holds once the cap slack `Θ ≥ 8Λ^m` and `D^c ≥ 16Λ^m`; the exponents of §5.4 satisfy those relations: the forward cuts `w_i = u_i − u_{i+2}` at every pass (the first included), the return cuts `u_i` with the first one a parameter `ζ ≥ 1` (the manuscript is `ζ = 1`, `V_1 ≍ D`, so that `(W_1, V_1]` waits for pass 3; the side cut `Z` only decides which permanent ranks above `V_1` go to side level one; `ζ > 1` gives longer first strips), and split and paired passes; (a variant forwarding everything below `D^ζ` at pass 1 also satisfies them; both are specializations of `schedule_exponents_gen`); the reverse Cauchy–Schwarz scaling `a_{i+1}² ≤ 4 N_i a_i` that (eq:band) uses follows from the other half of (eq:moment); at a paired pass `Z_j ≍ D^{t_j+3c}` is above twice both signed means when `D^{3c} ≥ 16Λ^i`, and `K_j < Z_j` when the companion cap is at most `2D^{t_j}Θ` and `4Θ < D^{3c}` | `relations_of_exponents`, `schedule_exponents_wait`, `schedule_exponents`, `schedule_exponents_gen`, `band_rel`, `paired_band_scale`, `comp_cap_lt` | `Routing/Scales.lean` |

What the induction takes as hypotheses, and from where:
- [`Pool.firstPass`](Pool/FirstPass.lean) proves `FirstPass` from the
  pooled counts and drift. [`Pool.start_spec`](Pool/Opening.lean) supplies
  the layouts and actual gates at initialization.
- [Central.received](Central/Accounting.lean) proves the three exact
  arrival fields for any fixed routing of the ranks.
- The main variance bound is `κ (marks + dev) + β a_i`, where
  `a_i = E D^uᵢ`. The companion uses `κ marks + β E`.
  [Central.main_gap and Central.aux_gap](Central/Corner.lean) check
  the different centering allowances. [Central.arrivals](Central/Arrivals.lean)
  supplies the pass-two bounds from the spectral graph, and
  [Central.third_fits](Central/ThirdCharge.lean) handles pass three.
  [Central.extend_four](Central/FourthFit.lean) supplies the mixed
  prefixes for both comparisons at pass four.
  The [remaining band descriptions](Central/Certificate.lean) must
  supply ordinary and paired intervals, their charges, discrepancies
  and lane distances from pass five onward.
- [Layout](Schedule/Layout.lean) proves `Relations` and `Dominated` for the
  computed integer columns, caps and cuts, using [the slack estimates](Global/Slack.lean).

The loss: `Λ = loss κ ρ β y₁ v₁ g₀ = y₁ + v₁ + g₀ + 5ρK + 2` with `K = κ(ρ+2) + 2β + 1`, so the
induction loses `Λ^{m+1}` in total. In the manuscript's setting every input is `T^{O(1)}`: `κ`
(the mixer constant `576 (t+1)^5`, `t = O(T)`, and `T^{O(1)}` bands), `ρ = 4`, `β ≤ 1` (once the
corner bound gives `r X T^{O(m)} ≤ 𝓔`), and `y₁, v₁, g₀` (Corollary "Pooled counts" and the drift).
[`Pool.permanent`](Pool/Permanent.lean) uses the schedule's larger
allowance `T^((j+13)m)` and proves a total loss of at most
`T^(2(j+13)m²)` when the number of types is at most `T^j` and the
arrival coefficients are at most `T^(j+12)`.

## Central and side routing, part 3. Pooled columns and transfers

The [pool proof guide](Pool/README.md) explains the data structures,
the finite estimates and the remaining connections to the complete round.

| Result | Lean | File |
| --- | --- | --- |
| Charged pool estimate without an additive error, using a padded last row | `Pool.variance`, `Pool.tails` | [Estimate](Pool/Estimate.lean) |
| Pooled counts with squared deviation at most `T^(j+12) rA` and signed drift at most `2E` | `Pool.Inputs.pooled`, `Pool.drift` | [Pooled](Pool/Pooled.lean), [Drift](Pool/Drift.lean) |
| Executable first signed rank formulas and their induction hypotheses | `Pool.opening_spec`, `Pool.start_spec` | [Opening](Pool/Opening.lean) |
| Mark bounds for side destinations, center overflow and the first comparison | `Pool.destinations`, `Pool.center_destination`, `Pool.side_one` | [Destinations](Pool/Destinations.lean), [SideOne](Pool/SideOne.lean) |
| Copied side budget and padding space under source and type limits | `Pool.next_level` | [Aggregate](Pool/Aggregate.lean) |
| Copied central charge given later arrivals and the per-type target | `Pool.returned_center` | [Return](Pool/Return.lean) |
| Separate price bounds for side trees, center trees and the opening | `Pool.side_cost_exponent`, `Pool.center_cost_exponent`, `Pool.opening_cost_exponent` | [Exponent](Pool/Exponent.lean), [CenterPrice](Pool/CenterPrice.lean) |

## Central and side routing, part 4. Paired passes and permanent outputs

The [central proof guide](Central/README.md) gives the hypotheses and
the flow of the proofs. The two-step recurrence uses the actual rounded
cuts. All formulas are independent of the assignment.

| Result | Lean | File |
| --- | --- | --- |
| Formula evaluation at every pass agrees with the computed counts | `Central.network_read`, `Central.pooled_network` | [Network](Central/Network.lean) |
| Excess positions and marks for a list, and signed conservation through the final pass | `Central.overflow_length`, `Central.overflow_count`, `Central.finish_signed` | [Excess](Central/Excess.lean), [Finish](Central/Finish.lean) |
| Cyclic deal, lane distances and first rejoining pass | `Central.second`, `Central.second_close`, `Central.third_main`, `Central.third_fits` | [Second](Central/Second.lean), [Distance](Central/Distance.lean), [Third](Central/Third.lean), [ThirdCharge](Central/ThirdCharge.lean) |
| Companion separation and the ordinary sources at pass four | `Central.waiting_main_only`, `Central.nonexpansion`, `Central.third_close`, `Central.extend_four` | [Separation](Central/Separation.lean), [Nonexpansion](Central/Nonexpansion.lean), [RejoinDistance](Central/RejoinDistance.lean), [FourthFit](Central/FourthFit.lean) |
| Permanent-mark bound for the formula outputs given descriptions from pass five, and the initial signed identity | `Central.before_contraction`, `Central.initial_bound`, `Central.initial_signed` | [BeforeContraction](Central/BeforeContraction.lean), [Verified](Central/Verified.lean) |
| Prices for routed ranks and cap-tree excess gates | `Central.delivery_bound`, `Central.overflow_bound` | [RankPrice](Central/RankPrice.lean), [ExcessPrice](Central/ExcessPrice.lean) |
| Signed equation after copying and interleaving lists that fit and preserve each sign's count | `Central.round_signed`, `Central.pack_cost` | [Pack](Central/Pack.lean) |

The full round still needs later routing, the ordered return layouts,
the per-type product bounds, and a complete accounting of the lists,
their capacities and their costs. See the
[current proof obligations](EXPLICIT.md#what-remains).

## Definitions to check

The following definitions specify the results above.

- `Formula α`: variables, Boolean constants, binary AND, binary OR (no negation).
- `Formula.eval`, and `Formula.leaves` (variable occurrences; constants cost nothing).
- `weight x`: the number of true inputs of `x : Fin n → Bool`.
- `Builder`, `Correct`, `LeafExponent`: the interface of the plan's final theorem
  `∃ build, Correct build ∧ LeafExponent build α ∧ PolyPrinter build`. `build n j` must compute
  the threshold `j + 1`, so the thresholds `1, …, n` are covered. See
  [`alpha`](Global/Exponent.lean) and [`PolyPrinter`](Printer/Encoding.lean).
- For the conditional theorem: `Global.Construction` and `Global.Construction.build`;
  `Global.Construction.Sound` and `Global.Construction.CostBound`, the hypotheses;
  `Global.signedDiff`; `Global.IsDensityReader`, Lemma 8's interface; and
  `Global.ReadoutGeometry`.
- For Lemmas 3–4: the notation `γ` (`Ranks/Valiant.lean`); `RandFormula` (finitely many
  formulas with weights `≥ 0` summing to one), `RandFormula.prob` and `boolInd`;
  `Formula.charge` with natural-number input costs; `smallestFormula`; `Formula.bestRename`,
  `rotations` and `blockRotations`; `thresholdGate`, `edgeRankFor`, `signedRankGate`,
  `signedTarget` and `signedRankFor`.
- For Lemma 5: `SlotTree` with `SlotTree.slots`, `SlotTree.height`, `SlotTree.raw` and
  `SlotTree.nodes`; `sortMarks`; the data flow `capPass`, `capMerge` and `capEmits`; the formulas
  `blockRank`, `capGate`, `capTree` and `capTreeHigh`; `SlotTree.ofList` and `balancedTree`;
  `cappedComparison`.
- For returning ranks: `hist`, `bump`, `numWords`, `histWeight` and `histC`; `DigitOp.f` and
  `DigitOp.d`; `Pos`, `bitsOf` and `subWires`; `StopKind` and `stopTest`; `RNode` with
  `RNode.marks` and `RNode.shape`, `leafNode`, `returnNodes` and `returnShapes`; `typeNodes` and
  `bandMarks`; `nodeOuts`, `nodeCost`, `nodeMass`, `mass`, `wordMult`, `relMult`, `totalCost`,
  `allRots` and `bestRots`; `DigitOp.congr` and `digit64Fin`.
- For the row mixer: `Spectral` (the graph provider's guarantee); `nextColor`, `stepL`, `walkL`,
  `lastColor`, `rowPerm` and `suffixPerm`; on the vertices `matchV`, `mAct`, `adj`, `suffixOp`,
  `nbOp` and `Centered`; `push` and `emb`; `leftEnd`, `rightEnd`, `endBlocks`, `cutEnds` and
  `cutBlocks`; `mixCount`, `Anchored`, `nodeCount` and `nodeMarks`.
- For the routing operations: `bindTree`, `clipPass`, `clipTail`, `sharedPass`, `sharedMerge` and
  `sharedEmits`; `IsNode`, `passCap`, `vcapPass`, `vcapMerge`, `vcapEmits`, `CapsMono` and
  `vcapGate`; `lowBit`, `highBit`, `pairLowMarks` and `pairHighMarks`; `sliceMarks`,
  `forwardPart`, `waitPart`, `permPart` and `intervalList`; `dealMarks` and `dealBit`;
  `twoResPerm`, `cdiv`, `laneLo`, `laneLen` and `laneCount`.
- For the signed induction: `deltaTable`; `survAbove`, `sSurvAbove`, `clipSigned`, `capExcess`,
  `sCapExcess`, `sqDev` and `meanQ`; `Passes` and its `N`, `A`, `F`, `surv`, `ssurv`, `fwd`,
  `wait`, `perm`, `sfwd`, `swait`, `sperm`, `excess`, `sexcess`, `mass`, `cmass`, `signed`, `var`,
  `cvar`, `dev` and `permSum`; the hypotheses `Passes.Arrivals`, `Passes.FirstPass`,
  `Passes.Relations` and `Passes.Dominated`; `lossK` and `loss`; `familyDev` and `bandDev`;
  `ExpRelations`, `ExpDominated` and `ScalesOf`.
- For the central network, see `Central.Routes`, `run`, `trace`,
  `network`, `finish`, `throughFour`, `buildFour`, `Bands.Valid`, `Fits`,
  `Description`, `Room` and `pack` in the [central guide](Central/README.md).
- For the finite digit operations: `wt` and `IsRankFam`; `splitRange`, `splitSum`, `splitFin`
  and `symFam`; `cell`, `colHeight`, `diagram`, `nonincLists`, `cellVal`, `diagramCheck`,
  `groupEmb` and `diagramOn`; `rank1`, …, `rank64`, their bases and `rank6Split`, `famOf`,
  `third5`, `sixLabels`, `kurzWords` and `kurzLabels`, `profile6555`, the cell trees of
  `CellTrees.lean`; the tables `table2`, …, `table64`; `DigitOp`, `sortDigit`, `digit2`,
  `digit4`; `BandRule`, `bands64`, `residueTerms`, `residueTest`, `bandOuts`, `digit64Outs`,
  `digit64Weights`, `digit64`; `residueBit`, `bandBits`, `gateBits`, `weightedSum`;
  `bandCosts` and `digit64Costs`.

`ExplicitMajorityChecks.lean` has one `#guard_msgs` axiom check for each theorem named in the
tables above (and for `Formula.eval_subst`). The build fails unless each uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Building

The root package uses Lean `v4.35.0-rc2` and Mathlib at
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. From the repository root run

```sh
lake exe cache get
lake --wfail build ExplicitMajority ExplicitMajorityChecks
```
