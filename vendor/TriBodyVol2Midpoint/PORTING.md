# TriBodyVol2Midpoint

[aghora-abraham-global-llc/tribody-vol2-lean-verification-final](https://github.com/aghora-abraham-global-llc/tribody-vol2-lean-verification-final/tree/ad80ca2b36f2732f04b0a6b971502383516dd8e057a36aeb83b25b29cf42803c), release `v1.5.0`, upstream Lean `v4.36.0`.

Copyright (c) 2026 Arya Arunachala Ananda Ghulam-e-Shah-e-Unmani / Aghora Abraham Global LLC.

The selected files are adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) and the original attribution metadata in [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).

- `TriBodyVol2/Core.lean` → `TriBodyVol2/Core.lean`
- `TriBodyVol2/MidpointAndManifold.lean` → `TriBodyVol2/MidpointAndManifold.lean`

Selected declarations include `TriBodyVol2.midpoint_involution`.

GPT-6.2 Sol medium extracted the declaration closure. Retained Vec3, add3, smul3, the midpoint relation and reversal theorem in their original files. Removed the unused Init.Data.Rat.Lemmas import and other declarations. The explicit universe binder u is required by Atlas's disabled autoImplicit setting. The surviving declarations and proof bodies retain their upstream text. For a supplied vector field on pairs of three-vectors over a Lean.Grind.Field, endpoints witnessing the implicit midpoint relation at step h witness the reversed relation at −h. The usual numerical interpretation uses a field of characteristic other than two. Existence, uniqueness, convergence, symplecticity and a particular force law are outside this relation-level result.

Human scientific review pending.
