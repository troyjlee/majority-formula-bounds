# Explicit thresholds in polynomial time

The current endpoint is [`Round.Algorithm.explicit`](Round/Assembly.lean).
It proves the following conclusion **under four hypotheses** about one algorithm.

```lean
∃ build : Builder, Correct build ∧ LeafExponent build alpha ∧ PolyPrinter build
```

The same builder handles every rank and every positive exponent slack.
For `j : Fin n`, the requested threshold is `j.val + 1`. The formula uses
binary AND and OR gates, and the size counts occurrences of input variables.
[`alpha_bounds`](Global/Exponent.lean) proves unconditionally that
`12.604366847215935 < alpha < 12.604366847215936`.
[`leaves_le_decimal`](Global/Exponent.lean) gives an eventual bound of
`n^12.604367` from the target leaf estimate.

## What remains

A proof of the unconditional theorem needs a concrete [`Algorithm`](Round/Assembly.lean)
with the following properties. Each row is a premise of `explicit`.

| Hypothesis | Remaining work |
| --- | --- |
| `Y.Graphs` | Produce three matching permutations for every positive width and prove that the [spectral test](Mixer/Certificate.lean) accepts them. The checker decides a proposed graph. The family still has to be constructed. |
| `Y.Sound` | Choose the remaining routes and prove [band descriptions](Central/Certificate.lean) from pass five, including lane order and the representative estimates at contractions. Construct the ordered return and transfer lists with their product and type bounds. Prove the lists fit, preserve each sign's total and maintain the next layout's invariant in [Step.Preserves](Round/Step.lean). |
| `Y.Prices` | Implement the private and shared cap trees for the priced layout. Combine the opening and side estimates with the local prices for paired bands, excesses and copying. Check all source multiplicities, return costs and finite-width losses against the schedule. |
| `Y.design.Generates` | Give one finite binary stack program producing the [compiled shared circuit](Printer/Generator.lean) from each sufficiently large query in polynomial time. This includes computing graphs, local searches, rotations, arithmetic on counts and labels, and building the circuit table. |

The first three hypotheses already give correctness and the leaf estimate by
[`Algorithm.valid`, `Algorithm.prices`](Round/Assembly.lean) and
[`Scheme.leafExponent`](Global/Assembly.lean). They also give a polynomial
bound on the size of the circuit code by
[`Algorithm.storage`](Printer/SizeBound.lean). The last hypothesis concerns
the front end of the printer. Its precise input and output are specified by
[`Side.Design.Generates`](Side/Assembly.lean).

## What Lean proves

### Initialization and readout

The [initialization](Init/Wiring.lean) uses **two sorts and one row shuffle**.
For each of `r` columns it sorts the `2P₀` slots, permutes each row using the
walk, and sorts the resulting columns again. The top half is the high sign.
[`Init.eval_sort`](Init/Columns.lean) identifies every output bit, and
`Init.signed` proves exact conservation of the signed difference.

This shortens the manuscript's three-sort initialization. The reason is that
`P₀ ≤ B³`, while the exponent of the mark budget `A` exceeds `7/4` in base
`D ≥ B`. For large inputs, [`Init.room`](Init/Budget.lean) proves

```text
4 · 144 · (⌈log₂(2P₀)⌉ + 1)⁵ · P₀ ≤ A².
```

The walk variance estimate and Cauchy–Schwarz now give at most `rA/2`
low ones. The high-zero count differs by at most one on the two critical
layers. [`Init.initialization`](Init/Wiring.lean) proves both strict budgets
and a total cost at most `B^51 · C₀` for every number of rounds, given the
spectral family. No separate initialization hypothesis enters `Algorithm.explicit`.

The [state](Round/State.lean) fixes the order of slots. The readout retains
the center and up to `2⌊√L⌋` side levels, then adds one true bit per baseline.
[`Round.tail_low` and `Round.tail_high`](Round/Marks.lean) sum the
per-level budgets. [`Side.omitted` and `Side.kept_bound`](Side/Readout.lean)
give at most `r/4` omitted marks of each sign and `4(keep+r) ≤ B⁶r`.
[`Global.Reader.reader`](Global/ReaderCost.lean) supplies the density reader
under the same spectral hypothesis. Its first gate has degree `B^20`.
Subsequent gates have degree `BT⁴` and shrink the population by a factor
of about `B` per layer. The construction chooses rotations by incoming cost.

### Charged pools and the opening comparison

[Pool proofs](Pool/README.md) cover the construction from sorted input
lists through the first signed comparison. They also give the numerical
bounds used to check the lists sent to the next round.

- [`Pool.variance`](Pool/Estimate.lean) proves the charged pool lemma with
  no additive error. A partial row is padded with correct constants
  before applying the same permutation as on a full row. This needs at
  most one reserved row per type.
- [`Pool.start_spec`](Pool/Opening.lean) connects the actual formulas
  to the first pass of the signed induction starting from `Init.Budget`.
  For subsequent rounds [`Pool.opening_spec`](Pool/Opening.lean) takes
  sorted source lists and a valid description of the marks and dimensions.
  [`Pool.permanent`](Pool/Permanent.lean) supplies the first-pass and
  schedule hypotheses for the signed induction.
- [`Pool.destinations`](Pool/Destinations.lean) and
  [`Pool.side_one`](Pool/SideOne.lean) bound the marks sent to each side
  destination. [`Pool.next_level`](Pool/Aggregate.lean) checks the copied
  budget and available space given a count of the incoming lists and
  their sources. [`Pool.returned_center`](Pool/Return.lean) checks the
  copied central charge given the return product bound.
- [`Pool.side_cost_exponent`](Pool/Exponent.lean) and
  [the two center bounds](Pool/CenterPrice.lean) give multipliers at most
  `D^(preCopy + ε)` for each of the three forests, for every positive
  `ε` and sufficiently large inputs. The shared merge above the private
  caps and the remaining passes still need their cost proofs.

### Central passes

The [central guide](Central/README.md) follows the formulas and the
proofs through the terminal cut. [`Central.network_read`](Central/Network.lean)
proves that the raw lists computed by the formulas have exactly the
counts of the two-step recurrence. For arbitrary fixed routes,
[`Central.finish_signed`](Central/Finish.lean) recovers the signed input
difference from permanent outputs and omitted side slots. This part
uses no spectral hypothesis.

[`Central.before_contraction`](Central/BeforeContraction.lean) bounds
total permanent marks by `T^(2(j+13)m²) E` under the input, graph and band
hypotheses. The first four passes have explicit destinations. Lean
verifies the cyclic deal into pass two and the two paired intervals
plus delayed prefix at pass three. [`Central.waiting_main_only`](Central/Separation.lean)
proves that all waiting strips lie above the companion's surviving
ranks at sufficiently large scales. At pass four the two main sources
and the companion source are ordinary prefixes.

The first missing receiver is pass five. It contracts the lanes.
From that pass onward the proof requires descriptions of the bands,
their endpoint charges, representative errors and lane distances.

[`Central.round_signed`](Central/Pack.lean) proves the signed equation
after copying and padding when the reorganized lists have room and
preserve the total count of each sign. [`Central.delivery_bound`](Central/RankPrice.lean)
and [`Central.overflow_bound`](Central/ExcessPrice.lean) price the routed
bands and the common-cap excess gates separately.

### Local analysis and the schedule

| Result | Where to inspect it |
| --- | --- |
| Exact rational Schur-complement test, including zero pivots. The matrix is `8wI + J − wAᵀA` for the adjacency matrix `A` of the three matchings. | [`Mixer.Elimination.check_iff`](Mixer/Elimination.lean), [`Mixer.certify_iff`](Mixer/Certificate.lean) |
| All six pressure inequalities for digit sizes 2, 4 and 64, with the weighted price for the actual common rotations. | [Binary logarithms](Schedule/BinaryLog.lean), [pressure witnesses](Schedule/Digits.lean), [`Schedule.return_prices`](Schedule/ReturnCost.lean) |
| All 234 listed comparisons in the limiting prefix, with strict normalized price margin above `0.0000028205` and geometry margin above `0.0000020689`. | [`Schedule.counts` and `geometry_bound`](Schedule/Certificate.lean), [`margin_bound` and `ordinal_bound`](Schedule/Uniform.lean) |
| Both parities of the geometric tail for every source from 14. The full common cap at every finite pass costs at most `preCopy + 32 m c` in exponent units. | [`full_tail` and `tail_slopes`](Schedule/Tail.lean), [finite perturbation](Schedule/Perturbation.lean), [`pass_ceiling`](Schedule/Uniform.lean) |
| Exact integer rounding of affine expressions in `v`. The fast comparison uses certified rational bounds. A close call reduces to integer arithmetic in `ℤ[√5]`. | [`Affine.down_eq`](Schedule/Exact.lean), [dyadic dimensions](Schedule/Rounding.lean) |
| Common lane widths divide exactly by each contraction. The integer caps, rank cuts and terminal conventions satisfy the signed induction's `Relations` and `Dominated` conditions. | [`lanes_mul`](Schedule/Columns.lean), [`layout_routing`](Schedule/Layout.lean) |
| Periodic side widths and polynomial populations. For sufficiently large inputs, each level has at most `n^14` columns and all slots together number at most `n^22` at each round. | [side scales](Side/Scales.lean), [`width_period`](Side/Levels.lean), [`Side.polynomial`](Side/Population.lean) |
| The diagonal argument accounts separately for the copies and the final population. It uses `mc → 0`, `log_B D → 1` and the accumulated polylogarithmic losses. | [scales](Global/Scales.lean), [slack](Global/Slack.lean), [population](Global/Population.lean), [`Family.leafExponent`](Global/Diagonal.lean) |

The [local search count](Ranks/SearchCount.lean) includes failed leaf budgets,
formula candidates with multiplicity and every truth-table assignment. For
each fixed `k` and positive `ε`, [`threshold_volume`, `signed_volume` and
`gap_volume`](Ranks/SearchGates.lean) bound this work by `n^ε` eventually for
arities up to `B^k`. These bounds concern candidate node evaluations.
Charging the bit operations of their implementation belongs to `Generates`.

### From the circuit to the printed tree

[`PolyPrinter`](Printer/Encoding.lean) uses Mathlib's
`Turing.TM2ComputableInPolyTime` with a finite alphabet on every stack.
The query encodes unary `n`, a zero delimiter and the one-based binary rank.
The output encodes the simplified tree in prefix order. Tags `00`, `01`,
`10`, `11` introduce a variable, constant, AND and OR respectively.
Ranks and zero-based variable labels take `⌊log₂ n⌋ + 1` bits in
least-significant-bit-first order. Both decoders preserve arbitrary trailing
bits. A formula with `s` variable occurrences needs at most
`(2s+1)(⌊log₂ n⌋+3)` bits after simplification.

1. [`Network.counts_eq`](Printer/Network.lean) justifies choosing wiring by
   unpadded leaf counts. [`Scheme.circuit_spec`](Printer/Generator.lean)
   proves that padding, folding constants and sharing pointers produces the
   same tree as the simplified specification. The row bound is the input
   count plus the sizes of the local templates and one extra row.
2. A [sharper accounting](Printer/Storage.lean) charges each new gate to
   variable occurrences. It works even for templates with arbitrary numbers
   of constants. [`Construction.circuit_length`](Printer/Capacity.lean)
   bounds the row count by the sum of the stage leaf counts plus the padded
   formula's leaves and `n+1`. [`Algorithm.storage`](Printer/SizeBound.lean)
   bounds every stage total and the compiled word length by one polynomial,
   uniformly in the query, before assuming a generator time bound.
3. The [four-stack machine](Printer/Unfold.lean) visits both children on
   every occurrence, even for equal pointers. For code length `L` and
   unfolded node count `s`, [`Circuit.computes`](Printer/Circuit.lean)
   bounds the run by `24(L+1)s + L + 2` steps and leaves only the output.
4. [Program composition](Printer/Program.lean) adds the two time bounds.
   [`PolyCircuit.polyPrinter`](Printer/Polynomial.lean) derives polynomial
   printing from polynomial circuit generation and a leaf exponent.
   [Finite exceptions](Printer/Finite.lean) allow all queries below a fixed
   cutoff to use elementary exact formulas.

## Checking the proofs

From the repository root, run `lake --wfail build ExplicitMajority ExplicitMajorityChecks`
or `./check.sh --replay` for both packages and kernel replay.
[The audit](../ExplicitMajorityChecks.lean) checks axiom dependencies and
includes executable tests for the spectral checker, partial and reversed
rows, lane permutations, paired cancellation, delayed strips, cap
overflow, copying and padding. The printer tests
use the exponential-size copy construction to exercise the stack machine
independently of the one-round theorem.
