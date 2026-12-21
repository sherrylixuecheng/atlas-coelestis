# CslibForest

The selected 9-module closure comes from [cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/183716a81d5c7cb46ad6b44df3e562bb7f09d8f8) at commit 183716a81d5c7cb46ad6b44df3e562bb7f09d8f8, licensed Apache-2.0 (root [LICENSE](LICENSE) copied unchanged). Upstream used Lean v4.37.0 with a newer Mathlib (b19a33db) and depends on leanprover/cslib, which Atlas does not use. The repository was still moving at the time of the pin, and the selected file is marked `-- upstream: candidate`.

Files keep their upstream paths under `CslibFrontier/`:

- `Init.lean`
- `Tactic/FailureNote.lean`, `Tactic/FinsetCard.lean`, `Tactic/LinarithCast.lean`, `Tactic/NatDegree.lean`
- `Foundations/Combinatorics/Expander/MarcusSpielmanSrivastava/Basic.lean`
- `Foundations/Combinatorics/Expander/MarcusSpielmanSrivastava/MatchingPolynomial.lean`
- `Foundations/Combinatorics/Expander/GodsilAndStrictRamanujan/Internal.lean`
- `Foundations/Combinatorics/Expander/GodsilAndStrictRamanujan/ForestMatchingPoly.lean`

The four tactic files and `Basic.lean` are byte-identical to upstream.

## Porting edits

Claude Opus 5.5 medium made all edits below. None changes a theorem statement or definition.

1. [`Init.lean`](CslibFrontier/Init.lean): the line `public import Cslib.Init` is replaced by a comment. leanprover/cslib is not a dependency of Atlas, and nothing in the selected closure uses a declaration from it; the module is now empty apart from its header and docstring.
2. [`Internal.lean`](CslibFrontier/Foundations/Combinatorics/Expander/GodsilAndStrictRamanujan/Internal.lean) and [`ForestMatchingPoly.lean`](CslibFrontier/Foundations/Combinatorics/Expander/GodsilAndStrictRamanujan/ForestMatchingPoly.lean): the aggregator import `public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava` is replaced by `public import …MarcusSpielmanSrivastava.Basic` and `public import …MarcusSpielmanSrivastava.MatchingPolynomial`. The aggregator also pulls in `MixedCharpoly`, `SpectralTwoLift`, interlacing-family and real-stability files that the selected declarations do not use.
3. [`ForestMatchingPoly.lean`](CslibFrontier/Foundations/Combinatorics/Expander/GodsilAndStrictRamanujan/ForestMatchingPoly.lean): added `public import Mathlib.Algebra.Polynomial.Roots`. Upstream received `Polynomial.roots` transitively through the aggregator removed in edit 2; it is used by the two root-bound theorems in this file.
4. [`MatchingPolynomial.lean`](CslibFrontier/Foundations/Combinatorics/Expander/MarcusSpielmanSrivastava/MatchingPolynomial.lean): renamed to the Atlas Mathlib names for the finite support of a permutation. Upstream Mathlib calls the `Finset` of non-fixed points `Equiv.Perm.supportFinset`; the Atlas pin calls the same `Finset` `Equiv.Perm.support` (`{x | f x ≠ x}`). Replacements: `.supportFinset` → `.support`, `Equiv.Perm.mem_supportFinset_iff` → `Equiv.Perm.mem_support`, `Equiv.Perm.notMem_supportFinset_iff` → `Equiv.Perm.notMem_support`, `Equiv.Perm.supportFinset_eq_empty_iff` → `Equiv.Perm.support_eq_empty_iff` (27 lines).

Style and deprecation warnings are left as upstream wrote them.

## Verification

The closure built on Atlas Lean v4.37.0-rc2 through the `CslibForest` Lake library (`globs = ["CslibFrontier.+"]`). No `sorry`, `axiom`, `native_decide` or `implemented_by` occurs in the selected files. The kernel audit of `Cslib.InterlacingFamilies.matchingPoly_eq_charpoly_of_isAcyclic` reported only `propext`, `Classical.choice` and `Quot.sound`. Human scientific review pending.
