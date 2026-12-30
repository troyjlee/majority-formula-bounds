# Upstream Lean modules

This directory contains the 110 upstream Lean modules transitively imported
by the proof. The sources come from [Anthropic's crypto-notes](https://github.com/anthropics/crypto-notes),
retrieved from the main branch on 2026-12-30. Only the required Lean sources
were included. The [source checksums](SHA256SUMS) identify the local snapshot.

| Directory | Upstream source |
| --- | --- |
| [Majority](Majority) | [Note 151, Majority](https://github.com/anthropics/crypto-notes/tree/main/notes/000151-majority-superquadratic-formulas/lean/Majority) |
| [Shared](Shared) | [Note 17, Shared](https://github.com/anthropics/crypto-notes/tree/main/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared) |

The upstream project offers [MIT](LICENSE-MIT) and [CC0 1.0](LICENSE-CC0)
licenses. The files here retain their original module names. The new proofs
are in the top-level GeneralMajority library. The upstream final theorem and
its original scale selection are outside this import closure.

To verify the stored source files, run `shasum -a 256 -c SHA256SUMS` from
this directory.
