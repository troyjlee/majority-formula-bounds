# General majority formula lower bound

[GeneralMajority.lean](GeneralMajority.lean) proves the following statement in Lean.
For every real $0<c<1/80$ there is a constant $b_c>0$ such that for every $n$
and every binary De Morgan formula $F$ computing majority,

$$
  F.\mathrm{size} \;\ge\; b_c\, n^2 (\log n)^c.
$$

Positive and negative literals are allowed. Each occurrence counts once and
constants are free. The same $b_c$ works for strict and weak majority. The
logarithm is natural, with Lean's convention $\log 0=0$. The proof covers
both even and odd $n$. It leaves the endpoint $c=1/80$ open.

| Theorem | What it proves |
| --- | --- |
| [`GeneralMajority.formula_bound`](GeneralMajority.lean) | The bound for each formula under either tie convention |
| [`GeneralMajority.majority_lower_bound`](GeneralMajority.lean) | The bound for $L(\mathrm{MAJ}_n)$ with the strict majority convention of Note 151 |
| [`GeneralMajority.one_hundredth`](GeneralMajority.lean) | The instance $c=1/100$ |
| [`Strong.jump_bound`](GeneralMajority/Middle.lean) | The same estimate for any function separating the two layers at distance one from $\lfloor n/2\rfloor$ |
| [`GeneralEdges.list_bound`](GeneralMajority/Decision.lean) | For a list of simple tests, the additive cost is at most $133952\,\theta/\eta$ and the fallback has coefficient one |

## Build and check

The project pins Lean **4.34.1** and Mathlib **d13f23b723b8a846827a245b89c10fc7d3f11612**.
With Elan available, run these commands from this directory. On a fresh checkout,
the first command downloads cached Mathlib objects.

```sh
lake exe cache get
lake --wfail build
LEAN_NUM_THREADS=5 lake env leanchecker -v GeneralMajority GeneralMajorityChecks Majority Shared
```

The build includes [axiom guards](GeneralMajorityChecks.lean) for all three
majority theorems. They require exactly `propext`, `Classical.choice` and
`Quot.sound`. The optional last command replays the declarations of each
project and upstream module through Lean's kernel with its imports loaded.
Lower the thread count on a machine with limited memory.

## Proof guide

The proof uses the [Lean development for Anthropic's Note 151](https://github.com/anthropics/crypto-notes/tree/main/notes/000151-majority-superquadratic-formulas/lean).
In particular it uses the [formula model](vendor/note151/Shared/Complexity/Definitions/Formula.lean),
[quadratic potential](vendor/note151/Majority/Slack/Measure.lean),
[segment decomposition](vendor/note151/Majority/Background/Segments.lean),
[degree tail](vendor/note151/Majority/SmallFormulas/RestrictedDegree.lean),
[gate defect estimate](vendor/note151/Majority/ParityShrinkage/Defects.lean)
and [survival of middle jumps](vendor/note151/Majority/SymmetricFunctions/Survival.lean).
The [upstream snapshot](vendor/note151/README.md) is included so the build
needs no other research checkout.

1. [Edges](GeneralMajority/Edges.lean) proves the deterministic edge estimate
   on a cube indexed by any finite type. [Cells](GeneralMajority/Cells.lean)
   identifies the internal sums with conditional averages using an involution
   that swaps unread bits. [Scan](GeneralMajority/Scan.lean) shows that whenever
   a simple test can fire in a cell it fires with probability at least $1/4$.
   This bounds the mean square number of queried bits by $448\theta$.
   [Decision](GeneralMajority/Decision.lean) combines this with the factor 299.
2. [Moments](GeneralMajority/Moments.lean) uses restricted degree, a two-stage
   restriction, Minkowski and Jensen to handle arbitrary fixed orders.
   [Index](GeneralMajority/Index.lean) orients edges by the first firing test.
   [Live](GeneralMajority/Live.lean) bounds the number of surviving tests
   using both potential and high moments. The small elaborator in Index
   resolves four private declarations from the upstream TinyTests module by
   their full names. It introduces no axioms.
3. [Scale](GeneralMajority/Scale.lean) fixes the parameters.
   [Defects](GeneralMajority/Defects.lean) charges departures from the simple
   class to gate slack. [Truncate](GeneralMajority/Truncate.lean) and
   [Segments](GeneralMajority/Segments.lean) control the cost of a defective
   list by truncating its two constant defaults separately.
4. [Waste](GeneralMajority/Waste.lean) bounds the loss of potential.
   [Survivors](GeneralMajority/Survivors.lean) and
   [Parity](GeneralMajority/Parity.lean) bound expected parity leaves at one
   rate. [Rates](GeneralMajority/Rates.lean) telescopes the masses across
   disjoint size bands to find a rate with small loss.
5. [Growth](GeneralMajority/Growth.lean) controls the rate range.
   [Middle](GeneralMajority/Middle.lean) compares shrinkage with survival,
   fixes the extra input to zero when $n$ is odd, and absorbs the finite
   initial range into the constant.

## Why the exponent approaches 1/80

The formal proof uses an integer $m\ge1$ and $0<q\le1$. Its gain parameter
is $a=q^m$. Write $\eta=(aq)^2$, $W=1/(\eta^4q)$ and
$\gamma=\eta q/W=q^{10m+12}$. The moment order is $4m+8$.
The tiny-test threshold is $\tau=\gamma^6q^{24}$, and the gate defect
allowance is $\delta=\gamma\tau$. Here $\delta$ denotes the allowance at
one gate, distinct from the interpolation parameter in the informal argument.

The number of scales is $\lceil1/(\gamma\delta)\rceil =
\lceil q^{-(80m+120)}\rceil$. For large $n$ choose
$q=(\log n)^{-1/(80m+122)}$. The two extra powers leave room for the
logarithm of the largest cut. This gives the exponent $m/(80m+122)$, and
every $c<1/80$ is below one of these exponents. The threshold for $n$
and the final multiplicative constant may depend on $m$.
