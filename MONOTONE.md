# Monotone majority lower bound

[MajorityLower.lean](MajorityLower.lean) proves the main claim of the note
*A lower bound from both ends of a pivotal edge*. For every natural number
$n$ and every fan-in-two monotone AND/OR formula $F$ computing exact majority,

$$
\operatorname{leaves}(F)\ \ge\ \frac{(n/2)^{50857/20000}}{61000}.
$$

The exponent is exactly $2.54285$. Each variable occurrence counts once.
Constants are free. A formula may repeat variables and the two children of
a gate may depend on the same inputs.

## Check the proof

From this directory, run

```sh
lake --wfail build
lake env leanchecker -v ExplicitMajority.Formula.Basic ExplicitMajority.Threshold MajorityLower MajorityLowerChecks
```

The first command builds the proofs and the [axiom checks](MajorityLowerChecks.lean).
The second replays the declarations in these modules through Lean's kernel.
The axiom checks require exactly `propext`, `Classical.choice` and `Quot.sound`.

The project pins Lean 4.35.0-rc2 and Mathlib in the toolchain and Lake manifest.
On a fresh checkout with Elan, run `lake exe cache get` before the build to
download cached Mathlib objects. The lower and [upper bounds](ExplicitMajority/README.md)
share the same [formula model](ExplicitMajority/Formula/Basic.lean) and
[threshold definitions](ExplicitMajority/Threshold.lean). The combined
[monotone bounds theorem](MajorityBounds.lean) applies both results to a
minimum-size formula for either tie convention.

## Statements

All four theorems are in the `MajorityLower` namespace.

| Theorem | Statement |
| --- | --- |
| `majority_lower_bound` | The displayed bound for either strict or weak majority. The choice of convention applies to the entire truth table. |
| `central_threshold_lower_bound` | The same bound with the lower of the two boundary weights given explicitly. |
| `uniform_moment_lower_bound` | For any monotone formula, the uniform average of the $2.54285$ power of sensitivity is at most the number of variable leaves. |
| `and_subadditive` | The edge-corrected score is subadditive at every AND gate under the allowed vertex weights. |

## Reading the proof

1. [Basic](MajorityLower/Basic.lean) defines the cube, pivotal coordinates and
   score. Each edge appears in both orientations, with a factor of $1/2$.
   Reflection gives OR subadditivity. Induction charges a fixed price per variable.
2. [Layers](MajorityLower/Layers.lean) chooses unnormalized weights that decrease
   geometrically away from the two central layers. The total weight cancels,
   giving the factor $1/61000$.
3. [Payments](MajorityLower/Payments.lean) states the two real inequalities
   `PoolLaw` and `SquareLaw`. [Geometry](MajorityLower/Geometry.lean),
   [Top](MajorityLower/Top.lean) and [Transport](MajorityLower/Transport.lean)
   reduce gate subadditivity to them by summing over the Boolean cube.
4. [Pool](MajorityLower/Pool.lean) proves the first inequality using a correction
   proportional to the difference between a mean and an individual count. The
   corrections sum to zero. [Numbers](MajorityLower/Numbers.lean) and
   [Constants](MajorityLower/Constants.lean) reduce rational power comparisons
   to integer inequalities checked by the kernel.
5. [Shape](MajorityLower/Shape.lean), [Deficit](MajorityLower/Deficit.lean)
   and [Estimates](MajorityLower/Estimates.lean) use the mean value theorem and
   curvature bounds for symmetric powers. [Means](MajorityLower/Means.lean)
   and [Bottom](MajorityLower/Bottom.lean) compare the two power means.
   [Gain](MajorityLower/Gain.lean), [Total](MajorityLower/Total.lean),
   [Normalize](MajorityLower/Normalize.lean) and [Square](MajorityLower/Square.lean)
   combine the cases and restore the original scale, proving `SquareLaw`.

The proof fixes $u=0.0155319$, uses $1.91282965$ as the Young inequality
coefficient and takes $K=3.827391$ as a rational upper bound for $2^q-2$.
The last minimization uses a tangent bound at $1.41421356$. These choices
change internal estimates while preserving the exponent and prefactor.
All numerical comparisons are part of the proof. The Python checker is
independent of this build.
