# statistical-kinetic-resolution

Source: [v1.1.0 at e1d3a0b9eacc7b2ad7474e1935b9733f258e80a2](https://github.com/xarryzero/statistical-kinetic-resolution/tree/e1d3a0b9eacc7b2ad7474e1935b9733f258e80a2/lean).
The two-file closure was selected from `lean/` and placed under the local
`StatisticalKineticResolution` module prefix. The upstream root `LICENSE`,
`lean/LICENSE.baseline` and `THIRD-PARTY-NOTICES.md` are included here.

Lean compatibility from upstream Lean v4.19.0 to Atlas Lean v4.37.0-rc2:

- `StatisticalKineticResolution/RateCoordinates.lean`. Remove the redundant
  `ring` after `field_simp` now closes the goal. Bound the null set by the
  singleton `{0}` with `measure_mono_null` in the proof for measures with no mass at zero.
- `StatisticalKineticResolution/PhysicalMomentModel.lean`. Update the
  `RateCoordinates` import to the local module prefix, specify the real type
  in the limit lemma, and use the current Mathlib probability-measure
  pushforward instance in place of the former helper.

The port preserves the declaration names and statements.

## KN-26 · Two survival moments

The fixed release already contains [`lean/TwoReadings.lean`](https://github.com/xarryzero/statistical-kinetic-resolution/blob/e1d3a0b9eacc7b2ad7474e1935b9733f258e80a2/lean/TwoReadings.lean),
byte-identical to the [predecessor repository's candidate file](https://github.com/xarryzero/kinetic-rate-resolution/blob/20cae0423a84329d6e865ebe1a6804a351fc8507/formal/TwoReadings.lean).
The original source notice credits Kaizhe Zhang's predecessor proof repository.
The existing MIT licence, predecessor MIT notice and third-party notices cover
the retained code and remain at their original pin.

The selected module retains `TwoReadings.Fits` and `TwoReadings.contactBound`.
Its proof replaces `Set.indicator_of_not_mem` with `Set.indicator_of_notMem`.
The first staged compatibility proof had an unconfirmed runtime model label.
The merger removed the unused two-point-law declarations, matrix import and
subsequent results, leaving the definitions and statement of the selection
unchanged. Only Atlas's Mathlib is needed.
[Exact patch against the registered release](TwoReadings.port.patch).
