# LiebThirring import and port

- Upstream: [scottnarmstrong/LiebThirring](https://github.com/scottnarmstrong/LiebThirring), Apache-2.0.
- Pinned upstream commit: `8bf4656f07f5aaa227b0b850d77b16976915bbd4` (2026-10-07; v1.0.0).
- Upstream toolchain: Lean/Mathlib `v4.35.0-rc2`; Atlas target: Lean/Mathlib `v4.37.0-rc2`.
- Imported subset: 183 Lean modules, the transitive source closure of four entry theorems. The upstream repository has 866 Lean modules. This import does not include its ionization, thermodynamic-limit or Thomas–Fermi results.
- `lakefile.toml` exposes the `LiebThirring` library as a non-default target. `CoelestisImports.lean` imports the four catalogue entry modules so they are built with Atlas's catalogue imports.

## Catalogue mapping

- MB-15.1: `LiebThirring.kinetic_lieb_thirring` — the three-dimensional kinetic inequality for normalized antisymmetric states, with Rumin's explicit coefficient. This is not presented as the sharp Lieb–Thirring constant.
- MB-16.1: `LiebThirring.baxter` — Baxter's electrostatic inequality for equal nuclear charges, including the positive nearest-other-nucleus correction.
- MB-17.1: `LiebThirring.stability_of_matter` — extended nonnegative-energy stability for bounded nuclear charges; collisions and infinite kinetic energy are allowed.
- MB-17.2: `LiebThirring.stability_of_matter_real` — real quadratic-form stability and Coulomb finiteness, with distinct nuclear positions and finite kinetic energy.

The exact theorem hypotheses are in the Lean declarations and the catalogue notes. These are upstream formalized results imported into Atlas; they are not Atlas-authored proofs. The catalogue marks scientific statement review as pending.

## Compatibility changes

Only compatibility changes for Lean/Mathlib 4.37 were made; theorem statements were not changed.

| File | Change |
|---|---|
| `Analysis/Hardy.lean`, `Analysis/HardyApproximation.lean` | Updated Schwartz `MemLp`/`toLp` and finite `eLpNorm` conversions for current Mathlib APIs. |
| `Analysis/MaximumPrinciple.lean` | Imported the local-extremum derivative lemma explicitly and qualified its use. |
| `Assembly/RealFormCurrying.lean`, `Kinetic/CurryingProduct.lean`, `Kinetic/CurryingProductBasic.lean`, `Kinetic/CurryingProductSurjective.lean` | Adapted finite `eLpNorm` and `MemLp` conversions to the v4.37 API. |
| `Assembly/RuminIntegral.lean` | Made the interval-membership to lower-bound conversion explicit. |
| `Electrostatics/EnergyDeficitHalfSpaceRadial.lean` | Used the current scalar power-derivative lemma and imported it explicitly. |
| `Electrostatics/PlanePolar.lean` | Qualified the polar-coordinate API and imported its current module. |
| `Electrostatics/SphereRealMarginal.lean` | Rewrote restricted scalar-multiple measure applications using the current `smul_apply` API. |
| `Electrostatics/SphereCap.lean` | Made measurable-set component types explicit for the cone intersection. |
| `Electrostatics/SlicingExceptional.lean` | Marked a definition noncomputable because its projection map is noncomputable. |
| `Fourier/Covariance.lean`, `Fourier/Functoriality.lean`, `Fourier/Schwartz.lean`, `Kinetic/FourierFactorTensor.lean` | Supplied the current nonzero-exponent argument to Schwartz `MemLp`/`toLp` coercion lemmas. |
| `Kinetic/CutoffProjection.lean`, `Kinetic/LayerCakeMass.lean`, `Kinetic/LowMomentumTest.lean` | Passed `NullMeasurableSet` arguments required by the current `MemLp` indicator API. |

## Verification

The four catalogue entry modules and their complete imported source closure build on the Atlas toolchain:

```sh
lake build +LiebThirring.Theorems.KineticLiebThirring:olean \
  +LiebThirring.Theorems.Baxter:olean \
  +LiebThirring.Theorems.StabilityOfMatter:olean \
  +LiebThirring.Theorems.StabilityOfMatterReal:olean
```

The four entry modules and `lake build CoelestisImports` passed. All four entry files are byte-identical to the pinned upstream versions. Lean's `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every entry theorem. Upstream deprecation warnings may remain.
