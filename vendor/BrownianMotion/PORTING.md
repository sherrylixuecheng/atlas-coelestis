# BrownianMotion port record

- **Upstream:** https://github.com/RemyDegenne/brownian-motion
- **Commit:** `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`
- **License:** Apache-2.0 (root [LICENSE](LICENSE) and [README.md](README.md) copied unchanged)
- **Upstream toolchain:** `leanprover/lean4:v4.36.0-rc2`
- **Atlas toolchain:** `leanprover/lean4:v4.37.0-rc2`, Mathlib `v4.37.0-rc2`
- **Admitted as:** shared foundation library (owner approval, 2026-12-20). No catalogue entry uses it yet.

## Selection

Every upstream library module under `BrownianMotion/` whose transitive import closure contains no
`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]` or `opaque`, and imports
nothing outside Mathlib, was kept. Comments and strings were stripped before the token scan. Module
names and paths are unchanged, so the files live under `vendor/BrownianMotion/BrownianMotion/`.
The Lake library is `BrownianMotion` with `globs = ["BrownianMotion.+"]`.

Kept: 69 modules (`Auxiliary/` 31, `Choquet/` 6, `Continuity/` 7, `Gaussian/` 8,
`StochasticIntegral/` 17 including `Quasimartingale/Basic` and `Quasimartingale/MaximalInequality`).

Not vendored (non-library material): `blueprint/`, `verso/`, `Manuscript/`, `home_page/`,
`scripts/`, the Verso page sources `BrownianMotion/Verso/Brownian.lean` and
`BrownianMotion/Verso/Processes.lean`, and the blueprint-only import list
`BrownianMotion/StochasticIntegral/MathlibImports.lean`.

Excluded because the module itself contains `sorry` (10):

- `Gaussian/IteratedLogarithm`
- `StochasticIntegral/ClassD`, `DoobLp`, `DoobMeyer`, `Komlos`, `LocalMartingale`,
  `OptionalSampling`, `QuadraticVariation`, `SquareIntegrable`, `UniformIntegrable`

Excluded because they import an excluded module (6): the umbrella root `BrownianMotion`,
`StochasticIntegral/ApproxSeq`, `ContinuousSquareIntegrable`, `DoobMeyerClassDL`,
`Quasimartingale/CadlagModification` and `Quasimartingale/CadlagModificationBanach`.

Brownian motion itself is not defined here: `ProbabilityTheory.IsPreBrownianReal` and
`ProbabilityTheory.IsBrownianReal` come from `Mathlib.Probability.BrownianMotion.Basic`, which this
library and `vendor/StochasticCalculus` both import, so the two libraries share one definition.

## Porting edits

Claude Opus 5.5 medium made all edits below. Each is an API-compatibility change for Atlas Mathlib
v4.37.0-rc2. No theorem statement or definition changes meaning.

1. [`StochasticIntegral/Cadlag.lean`](BrownianMotion/StochasticIntegral/Cadlag.lean): added
   `public import Mathlib.Analysis.Normed.Group.Continuity`. Upstream received the norm notation and
   `continuous_norm` transitively through `Mathlib.Topology.Order.Cadlag`, which no longer imports them.
2. [`Auxiliary/Jensen.lean`](BrownianMotion/Auxiliary/Jensen.lean): `MemLp` is now defined through
   `inhmgELpNorm`. `memLp_iff.2 ((eLpNorm_exponent_top hf).trans_lt …)` becomes
   `(memLp_exponent_top hf).2 (Ne.lt_top h)`, and two uses of `hg.ne` (finiteness of `eLpNorm g 1 μ`)
   become `hg.eLpNorm_ne_top`.
3. [`Auxiliary/MeasureTheory.lean`](BrownianMotion/Auxiliary/MeasureTheory.lean): Mathlib's
   `parallelepiped` now takes the scalar field explicitly and Mathlib now provides
   `zero_mem_parallelepiped` (for any ordered field), which clashed with the local lemma of the same
   name. The local `zero_mem_parallelepiped` is removed; `nonempty_parallelepiped` is stated with
   `parallelepiped ℝ v` and proved by Mathlib's `zero_mem_parallelepiped v`.
4. [`Choquet/MeasurableSection.lean`](BrownianMotion/Choquet/MeasurableSection.lean): almost-everywhere
   equality of sets now unfolds to a pointwise `↔`, so `propext hω.symm` becomes `hω.symm`.
5. [`StochasticIntegral/MonotoneProcess.lean`](BrownianMotion/StochasticIntegral/MonotoneProcess.lean):
   on Lean/Mathlib v4.37.0-rc2, `simp [restrict]` leaves the coercion of the unfolded
   `StieltjesFunction` structure literal unevaluated. Added the `rfl` lemmas
   `StieltjesFunction.restrict_apply` and `StieltjesFunction.rightContMono_apply`, and the six `simp`
   calls that unfolded `restrict` or `rightContMono` use them instead.
6. [`Gaussian/BrownianMotion.lean`](BrownianMotion/Gaussian/BrownianMotion.lean): Mathlib renamed
   `nndist` to `nnDist` and kept `nndist` as a deprecated alias, which `rw` does not see through. In
   `IsPreBrownianReal.isAEKolmogorovProcess` the rewrite `NNReal.sq_sqrt (nndist _ _)` becomes
   `NNReal.sq_sqrt (nnDist _ _)`; in `isKolmogorovProcess_preBrownian` the final `simp only` also
   unfolds `NNDist.nndist`.

Style and deprecation warnings are left as upstream wrote them.

## Verification

All 69 modules built on Atlas Lean v4.37.0-rc2 through the shared slot runner
(`skills/atlas-lean/scripts/lean_slot.sh build <modules>`). No `sorry`, `admit`, `axiom`,
`native_decide` or `implemented_by` occurs in the vendored files. `#print axioms` for
`ProbabilityTheory.isBrownianReal_brownian` and `ProbabilityTheory.exists_modification_holder`
reports only `propext`, `Classical.choice` and `Quot.sound`. Human scientific review pending.
