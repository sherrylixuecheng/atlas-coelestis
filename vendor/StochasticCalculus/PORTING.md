# StochasticCalculus port record

- **Upstream:** https://github.com/savarin/lean-stochastic-calculus
- **Commit:** `bde839683ba3cf1bf149355a40e9de9522babe92`
- **License:** Apache-2.0 (root [LICENSE](LICENSE) and [README.md](README.md) copied unchanged)
- **Upstream toolchain:** `leanprover/lean4:v4.35.0-rc3`, Mathlib `v4.35.0-rc3`
- **Atlas toolchain:** `leanprover/lean4:v4.37.0-rc2`, Mathlib `v4.37.0-rc2`
- **Admitted as:** shared foundation library (owner approval, 2026-12-20). No catalogue entry uses it yet.

## Selection

Every upstream library module whose transitive import closure contains no `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `@[extern]` or `opaque`, and imports nothing outside Mathlib, was
kept. Comments and strings were stripped before the token scan. All 66 modules of the
`StochasticCalculus` library qualify: the root `StochasticCalculus.lean` and the 65 files under
`StochasticCalculus/`. Module names and paths are unchanged. The Lake library is
`StochasticCalculus` with `globs = ["StochasticCalculus.*"]`.

Not vendored: the Palomar challenge statement `BlackScholesChallenge.lean` (it contains the
`sorry` stub by design), its solution `BlackScholesSolution.lean`, `comparator-black-scholes.json`,
`formalization.yaml`, `BLUEPRINT.md` and `scripts/`. The library theorem
`StochasticCalculus.BlackScholes.black_scholes` is vendored.

Brownian motion is not defined here: the library uses Mathlib's
`ProbabilityTheory.IsPreBrownianReal` and `ProbabilityTheory.IsBrownianReal`
(`Mathlib.Probability.BrownianMotion.Basic`), the same definitions that `vendor/BrownianMotion`
builds on. `StochasticCalculus.continuousBrownianVersion` only modifies a given Brownian motion on
a null set; it does not construct one.

## Porting edits

Claude Opus 5.5 medium made all edits below, in 19 files. Each is an API-compatibility change for
Atlas Mathlib v4.37.0-rc2. No theorem statement or definition of the library changes.

1. **`recall` checks of Mathlib signatures.** `recall` restates a Mathlib declaration and fails when
   Mathlib generalizes it; it declares nothing. Removed, with a one-line comment in place:
   `ContinuousLinearMap.flip_apply` in [`CameronMartin.lean`](StochasticCalculus/CameronMartin.lean)
   and [`CameronMartinTheorem.lean`](StochasticCalculus/CameronMartinTheorem.lean);
   `MeasureTheory.memLp_indicator_iff_restrict` in
   [`IteratedIntegral.lean`](StochasticCalculus/IteratedIntegral.lean);
   `MeasureTheory.lpMeas.ae_eq_zero_of_forall_setIntegral_eq_zero` in
   [`PredictableDensity.lean`](StochasticCalculus/PredictableDensity.lean). In
   [`FubiniLift.lean`](StochasticCalculus/FubiniLift.lean) the `recall` of
   `MeasureTheory.Integrable.mul_prod` drops the `[SFinite ν]` binder that Mathlib no longer has.
2. **Indicator lemmas now take `NullMeasurableSet`.** `MemLp.indicator`, `eLpNorm_indicator_le`,
   `memLp_indicator_const` and `memLp_indicator_iff_restrict` receive `h.nullMeasurableSet` instead
   of `h : MeasurableSet _`: `FubiniLift.lean` (1), `IteratedIntegral.lean` (1),
   [`ItoProcess.lean`](StochasticCalculus/ItoProcess.lean) (3),
   [`GBMLocalization.lean`](StochasticCalculus/GBMLocalization.lean) (6).
3. **`MemLp` is defined through `inhmgELpNorm`.** Where a proof produced `MemLp f p μ` from
   `eLpNorm f p μ < ∞`, it now goes through `memLp_iff_eLpNorm_of_ne_zero`:
   `GBMLocalization.lean` (1), [`ElementaryMartingaleIntegral.lean`](StochasticCalculus/ElementaryMartingaleIntegral.lean) (1),
   [`GirsanovCommonRefinement.lean`](StochasticCalculus/GirsanovCommonRefinement.lean) (1).
4. **`UniformIntegrable` stores `⨆ i, eLpNorm (f i) p μ < ∞`** instead of a uniform bound
   `∃ C, ∀ i, eLpNorm (f i) p μ ≤ C`. The second component is now built or consumed with
   `iSup_le`, `iSup_mono`, `iSup_comp_le`, `le_iSup` and `ENNReal.add_lt_top`:
   `ElementaryMartingaleIntegral.lean` (`uniformIntegrable_one_of_uniform_eLpNorm_two`),
   [`NovikovCondition.lean`](StochasticCalculus/NovikovCondition.lean) (one proof),
   [`Novikov.lean`](StochasticCalculus/Novikov.lean) (two proofs, including
   `UniformIntegrable.mono_norm`), and `GirsanovCommonRefinement.lean`
   (`UniformIntegrable.mono_norm_banach`, `comp_index`, `add_banach`, `nsmul_banach`).
   `UniformIntegrable.memLp` and `UniformIntegrable.memLp_of_tendstoInMeasure` now take `p ≠ 0`,
   supplied as `one_ne_zero` (three calls), and `UnifIntegrable.add` no longer takes `1 ≤ p` (one call).
5. **Other Mathlib signature changes in `PredictableDensity.lean`.**
   `lpMeas.ae_eq_zero_of_forall_setIntegral_eq_zero` takes only `p ≠ ∞`, so one `(by norm_num)`
   argument is dropped; almost-everywhere equality of sets is a pointwise `↔`, so `apply propext`
   is dropped.
6. **`nndist` renamed to `nnDist`.** Mathlib keeps `nndist` as a deprecated alias that `rw` and
   `simp` do not see through. Proofs about statements written with `nndist` unfold the alias first
   (`NNDist.nndist` added to one `rw` or `simpa` list each) in
   [`UniformPartitionSums.lean`](StochasticCalculus/UniformPartitionSums.lean),
   [`QuadraticVariation.lean`](StochasticCalculus/QuadraticVariation.lean),
   [`QuadraticVariationContract.lean`](StochasticCalculus/QuadraticVariationContract.lean),
   [`GirsanovFourierIncrement.lean`](StochasticCalculus/GirsanovFourierIncrement.lean) and
   [`CrossVariationProcess.lean`](StochasticCalculus/CrossVariationProcess.lean).
7. **Imports no longer received transitively.** Added
   `public import Mathlib.Analysis.Calculus.Taylor` to [`ItoFormula.lean`](StochasticCalculus/ItoFormula.lean)
   (for `taylor_mean_remainder_lagrange_iteratedDeriv`) and
   `public import Mathlib.Order.SuccPred.IntervalSucc` to
   [`WeightedBracketRiemann.lean`](StochasticCalculus/WeightedBracketRiemann.lean)
   (for `Monotone.pairwise_disjoint_on_Ioc_succ`).
8. **Tactic closure changes.** In `IteratedIntegral.lean` a trailing `rfl` after `norm_num [nndist]`
   is removed because `norm_num` now closes the goal. In
   [`DoleansDadeExponential.lean`](StochasticCalculus/DoleansDadeExponential.lean)
   `continuousMonotoneStieltjesFunction_apply` gains a final `rfl`: `simp` no longer evaluates the
   coercion of a `StieltjesFunction` structure literal.

Style and deprecation warnings are left as upstream wrote them.

## Verification

All 65 modules under `StochasticCalculus/` built on Atlas Lean v4.37.0-rc2 through the shared slot
runner (`skills/atlas-lean/scripts/lean_slot.sh build <modules>`), and the root
`StochasticCalculus.lean` elaborated with `lean_slot.sh lean`. No `sorry`, `admit`, `axiom`,
`native_decide` or `implemented_by` occurs in the vendored files outside prose comments. `#print axioms`
for `StochasticCalculus.BlackScholes.black_scholes`,
`StochasticCalculus.GirsanovDensityData.isPreBrownianReal_girsanovShiftedBrownian_predictable`,
`StochasticCalculus.exists_ito_formula_of_characteristics`,
`StochasticCalculus.quadraticVariation_brownian_interval` and
`StochasticCalculus.norm_naturalItoIntegral` reports only `propext`, `Classical.choice` and
`Quot.sound`. Human scientific review pending.
