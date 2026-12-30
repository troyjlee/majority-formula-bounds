# Pooled columns, the opening comparison and transfers

All names below are in `ExplicitMajority.Pool` unless qualified. The
[construction guide](../EXPLICIT.md) lists the remaining premises of
the polynomial-time theorem.

## Reading the formalization

Start with [`start_spec`](Opening.lean). Take a positive number `r` of
baselines, a scale `l ≥ 4096`, and a graph family satisfying `Good`.
Suppose the two initialization sorts have produced a state satisfying
`Init.Budget`, with signed difference at most `r` in magnitude. For any
continuation of the pass tables, Lean proves both facts below.

1. The first row of each table is filled with the actual pooled counts,
   with zero companion counts. These tables satisfy
   [`Routing.Passes.FirstPass`](../Routing/Induction.lean).
2. The monotone formulas produced by `opening` evaluate to the signed rank
   tests on the integer `A` used by that induction. Each test clips the
   low and high counts separately, then subtracts them.

[`opening_spec`](Opening.lean) works on later layouts. Its hypotheses
include sorted marks and [`Inputs.Valid`](Inputs.lean) on both signs.
The latter specifies the dimensions, charge, type limits and agreement
with the state's mark counts. In the initial round [`start_valid`](Start.lean)
derives those facts directly from `Init.Budget`. The first round has no
side levels.

[Layer](Layer.lean) and [Wiring](Wiring.lean) hold the source labels.
[Gate](Gate.lean) pads the columns and uses the signed rank search with
cost-based rotations. All placements are independent of the Boolean
assignment. The profiles record mark lengths for use in proofs.

## Charged pool lemma and two resolutions

For one sign, let a type have `M` lists, each of length `h`, containing
`m` marks altogether. The charge of the type on `r` columns is
`max(1,M/r) m`. The construction assumes that one of `M,r` divides the
other. This holds for dyadic dimensions. [`Shape.make`](Deal.lean)
constructs the indexing in both cases. Reversing suffix lists makes
the marks prefixes.

Here the last partial row of each type is filled with correct constants
**before** shuffling. This gives an anchored prefix even in that row.
The implementation uses at most one extra row per type. The
[capacity proof](Estimate.lean) and [fine capacity proof](Slots.lean)
account for this reservation explicitly. Each shuffle preserves all
additive prices that vanish on the padding.

Let `J*` be the total charge, `q` the number of types, and `p` an upper
bound on the padded height. For the row mixer on a spectral graph,
[`variance`](Estimate.lean) proves

```text
Σⱼ (yⱼ − mean y)² ≤ q · 144 · (⌈log₂ p⌉ + 1)⁵ · J*.
```

There is no additive error per column. [`tails`](Estimate.lean) and
[`overflow_le`](Overflow.lean) give the corresponding absolute deviation
and overflow bounds. The latter uses integer counts and a positive
cutoff at least twice the mean.

For side level `i`, the intermediate width is `z = max(r,r Sᵢ/d)`.
[`sideWire`](SideWires.lean) splits the intermediate columns into lanes
with the composed row permutation. To control the differences between
lane means, [`lane_bounds`](Lanes.lean) brackets each lane's total
between the sum of the floor quotients and that sum plus `z`. Centering
about the lower endpoint costs at most the lane's mass in squared
deviation. [`fine_variance`](Fine.lean) and [`level_mix`](SideMix.lean)
apply to every level. [`near_count`](Agreement.lean) identifies the raw
group count used by a nearby cap tree with the count used by the center.

## From the pooled counts to the next layout

Write `J = rA`, `E = r D^(1−2v)`, and assume at most `T^j` types per pool.
The following proofs have separate inputs, so each can be used while
the remaining wiring is under construction.

| Result | Scope |
| --- | --- |
| [`Inputs.mean`](Inputs.lean), [`Inputs.pooled`](Pooled.lean), [`drift`](Drift.lean) | The mean is at most `A(1+1/(U(H−1)))`. Each sign has squared deviation at most `T^(j+12) J`. The signed drift is at most `2E`. |
| [`permanent`](Permanent.lean) | For sufficiently large scales the permanent count is at most `T^(2(j+13)m²) E` given the later arrivals and mixer coefficients between zero and `T^(j+12)`. |
| [`Shape.ordered_copies`](Copy.lean), [`returned_center`](Return.lean) | Consecutive copies preserve orientation and multiply costs and charge by the copy count. The central charge after copying fits the budget given a bound on the number of types, conservation against the permanent count, and the per-type list-count times mark-count target. |
| [`Block.product_bound`](Product.lean) | Combines [mixed block moments](Blocks.lean) with the two digit stopping rules. Assumes a bound on each block mean and the conversion `P M′ ≤ M₀ · positions`. |
| [`side_one`](SideOne.lean), [`center_destination`](Destinations.lean) | The first comparison's excess and signed tail above `BUH²` pay for the transfer to level one. Center overflow past `K` pays for the transfer to the prescribed first exterior level. |
| [`destinations`](Destinations.lean) | For each fixed `a` and large scales, every transfer from a side level consumes at most a `T^(−a)` fraction of the destination budget after copying. [Reference cutoffs](Reference.lean) account for the root and all emitted lists. |
| [`prefixSize_eq`](Capacity.lean), [`reference_lists`, `outward_lists`, `center_lists`](Types.lean) | The reference prefix volume is exact. At a fixed height the nonempty lists are bounded by the raw marks or slots below disjoint nodes. |
| [`next_level`](Aggregate.lean) | For a level with at most `depth+4` incoming sources satisfying the stated mark and volume bounds, the copied lists occupy at most a quarter of the slots. The supplied type count and multiplicities allow all the last lane blocks to be padded. |

For each positive exponent slack, [`side_cost_exponent`](Exponent.lean),
[`center_cost_exponent` and `opening_cost_exponent`](CenterPrice.lean)
bound the charges of the actual forests separately by
`D^(preCopy + ε)` times the corresponding input costs. The side estimate
is uniform over levels, including the distant ones.

## Remaining connections

The [central network](../Central/README.md) computes the later pass
tables and proves the exact arrival identities for every route. The
variance estimates need band descriptions from pass four onward.
The full round must select and transpose the permanent lists, bound
their means and multiplicities, and verify the product target. The
assembly must also enumerate the side slices and their types, check
the source allowances, and sum all costs. The [packing proof](../Central/Pack.lean)
needs a length bound and conservation of each sign's marks after the
lists have been reorganized. These are
parts of the `Sound` and `Prices` premises of
[`Algorithm.explicit`](../Round/Assembly.lean).
