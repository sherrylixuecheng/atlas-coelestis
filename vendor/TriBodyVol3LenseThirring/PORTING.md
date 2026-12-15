# TriBodyVol3LenseThirring

[aghora-abraham-global-llc/tribody-vol3-lean-verification-final](https://github.com/aghora-abraham-global-llc/tribody-vol3-lean-verification-final/tree/e93eca767a0e195e81ae282aee6de8d745e9d04edafbd8c3ae7d5783213582c6), release `v1.5.0`, upstream Lean `v4.36.0`.

Copyright (c) 2026 Arya Arunachala Ananda Ghulam-e-Shah-e-Unmani / Aghora Abraham Global LLC.

The selected files are adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) and the original attribution metadata in [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).

- `TriBodyVol3/Core.lean` → `TriBodyVol3/Core.lean`
- `TriBodyVol3/AutomatonAndChronometry.lean` → `TriBodyVol3/AutomatonAndChronometry.lean`

Selected declarations include `TriBodyVol3.lense_thirring_energy_orthogonal_and_polar_torque`, `TriBodyVol3.lense_thirring_iers_2010_equivalence`.

GPT-6.2 Sol medium extracted the declaration closure. Retained Vec3, dot3, cross3, lenseThirringAcc and two selected identities in their original files. Removed the unused Init.Data.Rat.Lemmas import and unrelated declarations. The explicit universe binder u is required by Atlas's disabled autoImplicit setting. The surviving declarations and proof bodies retain their upstream text. For the supplied acceleration a = 2ω × v, the coordinate identities give instantaneous zero work and the torque in the specified axial geometry. A second identity equates two polynomial forms of the acceleration after factoring out the common radial coefficient. The selected statements do not derive the acceleration from Einstein equations or integrate an orbit or its precession.

Human scientific review pending.
