# Majority formula bounds

Lean proofs of lower and upper bounds on the number of variable occurrences
in binary Boolean formulas for exact majority. Constants are free. Both tie
conventions are covered.

| Model | Lower bound | Upper bound |
| --- | --- | --- |
| Monotone AND/OR formulas | $(n/2)^{2.54285}/61000$ | $O(n^{\gamma})$ |
| De Morgan formulas with negated literals allowed | $\Omega_c(n^2(\log n)^c)$ for every fixed $0<c<1/80$ | The monotone construction also computes majority in this model. |

Here $\gamma=2+\log 2/\log(\sqrt{5}-1)\approx 5.27056$ is Valiant’s exponent.

## Main results

- [**Two-sided monotone bounds**](MajorityBounds.lean).
  `MajorityBounds.monotone_bounds` proves that a minimum-leaf formula
  satisfies both bounds in the first row. It uses the same formula type
  and leaf count for both inequalities.
- [**Monotone lower bound**](MajorityLower.lean).
  `MajorityLower.majority_lower_bound` applies to every monotone formula.
  The [proof guide](MONOTONE.md) explains the edge argument and the
  sensitivity moment bound.
- [**General lower bound**](general/GeneralMajority.lean).
  `GeneralMajority.formula_bound` allows negative literals.
  `GeneralMajority.one_hundredth` gives the instance $c=1/100$.
  The [proof guide](general/README.md) describes the use of
  [Anthropic’s Note 151](general/vendor/note151/README.md).
- [**Threshold upper bounds**](ExplicitMajority/Ranks/EdgeRank.lean).
  `ExplicitMajority.exists_threshold_le_pow` proves the size bound for
  every threshold. The [gate construction](ExplicitMajority/Ranks/Gates.lean)
  uses exhaustive search. The [upper-bound guide](ExplicitMajority/README.md)
  also describes the partial formalization of a polynomial-time construction
  and lists the hypotheses of its [global theorem](ExplicitMajority/Global/Construction.lean).

## Build

Install [Elan](https://github.com/leanprover/elan). The two Lake packages
pin different Lean and Mathlib versions. From the repository root, fetch
the caches once and build the proofs and axiom checks.

```sh
lake exe cache get
(cd general && lake exe cache get)
./check.sh
```

Run `./check.sh --replay` to also replay the compiled declarations through
Lean’s kernel. Set `LEAN_NUM_THREADS` to reduce parallelism on a machine
with limited memory.

| Package | Lean | Build separately |
| --- | --- | --- |
| Root, monotone lower and upper bounds | 4.35.0-rc2 | `lake --wfail build` |
| [General lower bound](general/) | 4.34.1 | `(cd general && lake --wfail build)` |

The original `MajorityLower` package name and import paths are preserved.
