# Central passes and permanent outputs

[Central.before_contraction](BeforeContraction.lean) is the combined
statement. It applies to sorted, valid inputs on a positive number
of baselines with the side
budget and drift hypotheses of the round. For sufficiently large scales,
a spectral graph family and a [band description](Certificate.lean) from
pass five onward imply

```text
low permanent marks + high permanent marks ≤ T^(2(j+13)m²) E
low permanent marks − high permanent marks
  + omitted low marks − omitted high marks = signed input difference.
```

Here `j` bounds the number of input types by `T^j`, `m` is the number
of passes and `E = r D^(1−2v)`. All four counts refer to the stage
before redistribution and copying. The routes can depend on dimensions
and incoming prices. They are fixed before the assignment is evaluated.

## Exact accounting

[Routes](Run.lean) assigns one receiving column to each pairing, sign,
source column and rank. The two functions `now` and `later` land one
and two passes ahead. A zero-based row `q` represents rank `q+1`.

| Rows from pass i | Destination |
| --- | --- |
| `[0, Wm)` | Main comparison of pass i+1 |
| `[Wm, W)` | Companion of pass i+1 |
| `[W, V)` | Main comparison of pass i+2 |
| `[V, ∞)` | Permanent output through the last possible rank |

The [count recurrence](Run.lean) starts with an empty pass zero and the
pooled counts at pass one. The [formula network](Network.lean) builds
separate lists of raw inputs for both comparisons and both signs.
[Signed rank gates](Comparator.lean) operate on these lists. Pairing a
main low bit with a companion high bit uses AND for the low output and
OR for the high output. The other pairing interchanges the comparisons.
A high mark is a zero. For example, signed inputs `+5` and `−3` leave
low marks at ranks four and five.

- [network_read](Network.lean) equates evaluation with the count recurrence
  at every pass. [received](Accounting.lean) gives all three exact fields
  of `Passes.Arrivals` for arbitrary routes.
- [overflow_count and overflow_length](Excess.lean) give the mark count
  and list length of actual excess gates. Each merge emits only the
  ranks above its cap through the merge length. [output_count](Tails.lean)
  adds the survivors above the return cut.
- [balance and complete](Balance.lean) account for the strip still in
  flight. The penultimate pass has no waiting strip and the last pass
  returns everything.
- [finish_signed](Finish.lean) proves signed conservation for the
  formulas under the input agreement and order hypotheses. It needs
  neither a graph bound nor an estimate on lane distances.
  [initial_signed](Verified.lean) specializes it to `Init.Budget`.
  There are no omitted side levels in this case.

## Where the estimates enter

[throughFour](Fourth.lean) installs the edges into passes two through
four. [buildFour](BeforeContraction.lean) uses them in the full network,
whose later destinations remain parameters.
[second](Second.lean) proves that each comparison at pass two has
variance at most `T^10` times its arriving mass for `l ≥ 4096`.
The two strips start separate residue cycles. The high sign reverses
the residues. All lanes use the same walk on the quotient row.

At pass three, [third_main](Third.lean) identifies the counts
from two immediate paired intervals and one delayed prefix per sign. [second_close](Distance.lean) bounds the sum of absolute
differences between two lanes by `2r` for each clipped signed count.
The immediate part has lane spread at most `8r` and the delayed part
at most `r`. [third_fits](ThirdCharge.lean) uses the integer floors of
the raw signed means and pays for the special intervals by the first
moment at pass two. The companion is empty.

At pass four the main comparison takes the initial strip from pass
three and the waiting strip from pass two. The companion takes the
rest of the forwarded ranks from pass three. [waiting_main_only](Separation.lean)
proves a general separation result. At a split, the exponent of the
next forward cut exceeds the companion cap exponent by exactly `16c`.
For large scales this absorbs the full integer boost and the rounding
loss. Without a split the companion is empty.

[nonexpansion](Nonexpansion.lean) bounds the sum of absolute differences
between two mixed prefix profiles by the corresponding distance between
their inputs. For intervals it charges the two endpoints separately.
[third_close](RejoinDistance.lean) obtains a bound of `34r` between any
two lanes of the clipped main count at pass three. Including the delayed
strip costs at most another `2r`. [extend_four](FourthFit.lean) verifies
all the band hypotheses at pass four using this bound and exact
[ordinary prefix descriptions](PrefixFit.lean).

For each remaining pass, [Description](Certificate.lean) requests band
data for both signs of the main comparison and, at even passes, both
signs of the companion. [odd_empty](Unpaired.lean) covers all odd
receivers, including the last pass when it is odd. The data must satisfy
[Valid](Bands.lean) and [Fits](Profiles.lean).

- At most `T²` interval families enter each lane. The row bit count
  plus one is at most `7T`. Ordinary intervals have a common endpoint.
  Special intervals have integer reference endpoints.
- The cost summed over lanes is the ordinary mass plus the two endpoint
  deviations of each special interval. It is at most `T² (b + a)`, where
  `b` is the arriving mass plus the preceding first moment for the main
  comparison and the arriving mass alone for the companion.
- The squared discrepancy of the actual counts from the representative
  counts sums to at most `a`. Exact descriptions have zero discrepancy.
  Here `a = E D^uᵢ` for the main comparison and `a = E` for the companion.
- The difference of any two lane totals is at most `r T^(q m) Fᵢ`
  for a fixed positive integer `q` and the rounded contraction `Fᵢ`.

[gap_bound](Corner.lean) uses the exact product of the contracted lane
count and `Fᵢ` to remove one factor of the contraction from the
between-lane variance. The remaining factor fits in the main allowance
since `δᵢ ≤ uᵢ`. The companion always has full width. This is why the
main additive term in [Arrivals](../Routing/Induction.lean) can use the
pass scale while the companion term keeps `β E`. The previous uniform
estimate suffices by `Arrivals.scaled`.

[later_of_description](Certificate.lean) derives the variance estimates
from these conditions, with both coefficients bounded by `T^(j+12)`.
[extend](Verified.lean) supplies pass three and [arrivals](Arrivals.lean)
supplies pass two and all exact fields. [finish_bound](Bounds.lean)
applies the signed induction to the permanent formulas.
[initial_bound](BeforeContraction.lean) takes the inputs directly from
the initialization invariant.

## Packing and costs

[round_signed](Pack.lean) proves the signed equation of the round after
copying by `2^l · copies l` and placing the high and low lists in the
even and odd slots. It needs lists that fit and preserve each sign's
mark total, including side marks. [pack_cost](Pack.lean) charges only
the copies. [delivery_bound](RankPrice.lean) prices the actual paired
gates on any interval, and [overflow_bound](ExcessPrice.lean) charges
the emitted gates to the raw cap tree.

## Open work

The next missing description is pass five, the first contraction.
The proof still needs destinations, corner order and representative
estimates for the later passes. The common-cap network
gives the counts needed by the induction. The cost analysis also needs
the manuscript's private and shared trees, the division into priced
bands and a proof that the reorganized outputs have the same counts.
The permanent lists have to be transposed and processed by the digit
operations, combined with the side transfers, and placed within the
allocated capacities with the required order and type bounds. The
[construction guide](../EXPLICIT.md) tracks the separate graph and
circuit-generation obligations.
