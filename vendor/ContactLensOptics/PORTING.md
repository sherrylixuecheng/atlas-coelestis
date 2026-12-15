### EL-32 · ContactLensOptics

[p01-verified-cl-optics](https://github.com/hamiltoneyeinc/p01-verified-cl-optics/tree/d7bfe371abb99a55f1ff2a13b231154ca6d24f5b), Apache-2.0, release `v1.0.0`.

The release has no toolchain pin. The README describes Lean 4.12.0 for its generated artifact. PowerVector is unchanged. In `OptoFormalCore/TearLens.lean`, remove the redundant `ring` at upstream line 45 in `sam_fap_rule_error_bound` because `field_simp` now closes the goal. The statement is unchanged. Fixer credited to GPT-6.1 Sol medium.

The real double-angle power-vector model gives the residual cylinder for a pure cylindrical correction after axis rotation, including the wrong-sign rotation convention. For the thin tear-lens formula with index 1.336, radii 7.0–8.6 mm and radius difference at most 0.3 mm, the error of the linear SAM–FAP approximation is at most 0.56 D, with an in-domain witness exceeding 0.47 D. These are optical model results. Clinical efficacy, exact ray tracing, vergence transport and FormalGen certificates are outside this selection. Human scientific review pending.

Pinned upstream sources:

- [`lean/OptoFormalCore/PowerVector.lean`](https://github.com/hamiltoneyeinc/p01-verified-cl-optics/blob/d7bfe371abb99a55f1ff2a13b231154ca6d24f5b/lean/OptoFormalCore/PowerVector.lean)
- [`lean/OptoFormalCore/TearLens.lean`](https://github.com/hamiltoneyeinc/p01-verified-cl-optics/blob/d7bfe371abb99a55f1ff2a13b231154ca6d24f5b/lean/OptoFormalCore/TearLens.lean)
