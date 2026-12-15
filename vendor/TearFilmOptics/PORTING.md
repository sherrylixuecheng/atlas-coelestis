### EL-33 · TearFilmOptics

[p11-tear-bv-stability-odes](https://github.com/hamiltoneyeinc/p11-tear-bv-stability-odes/tree/24c2c3aff69090f9de04638014b111321d7d46a3), Apache-2.0, release `v1.0.0`.

The release ships no toolchain pin. The README describes Lean 4.12. In `OptoFormalWave3/TearFilmWavefront.lean`, update the moved square-root import, apply `ring` only to goals left by `field_simp`, and normalize the same exponential chain-rule proof with `simpa only [Function.comp_def, mul_one, neg_mul]`. Definitions, statements and physical assumptions are unchanged. Fixer credited to GPT-6.1 Sol medium. Upstream attribution to Christopher Hamilton is unchanged.

A linear capillary relaxation model with constant forcing dJ and nonzero relaxation rate k has the exhibited zero-initial-data solution (dJ/k)(1 − exp(−kt)). Positive dJ, k and t give a depth strictly between zero and both dJ t and dJ/k. Separately, for nonnegative RMS optical path difference, positive wavelength and a critical Strehl ratio in (0,1], the defined Maréchal exponential approximation crosses that threshold exactly at the stated RMS bound. Full lubrication PDE derivation, exact wave-optical Strehl and clinical tear-breakup prediction are outside the selection. Human scientific review pending.

Pinned upstream sources:

- [`lean/OptoFormalWave3/TearFilmWavefront.lean`](https://github.com/hamiltoneyeinc/p11-tear-bv-stability-odes/blob/24c2c3aff69090f9de04638014b111321d7d46a3/lean/OptoFormalWave3/TearFilmWavefront.lean)
