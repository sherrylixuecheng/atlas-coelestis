# PPTThreeQubit

Selected from [`v0.2`](https://github.com/cmbant/ppt-gme-three-qubit/tree/28f3b5458d2e8f3928709908a8159c26ea15e1f8) at commit `28f3b5458d2e8f3928709908a8159c26ea15e1f8`.
The repository [licence](LICENSE) grants MIT terms for code under `lean/` and `verifiers/`.
The selected files are all from `lean/PPTThreeQubit/`. The upstream manuscript has separate
CC BY 4.0 terms. The four-module transitive closure uses Mathlib and contains no bundled third-party code.

Upstream Lean v4.34.0. Atlas builds this selection with Lean and Mathlib v4.37.0-rc2.
The Lake target sets `autoImplicit = true` to match upstream elaboration of the implicit
parameter `s` in `Witness.lean`.
`Basic.lean`, `Witness.lean` and `Criterion.lean` retain the original bytes.

In [`FamilyGME.lean`](https://github.com/cmbant/ppt-gme-three-qubit/blob/28f3b5458d2e8f3928709908a8159c26ea15e1f8/lean/PPTThreeQubit/FamilyGME.lean#L39-L51),
omit the display-expansion lemma `rhoT_eq`, including its docstring, proof, and trailing blank line.
Its matrix simplification proof did not compile against Atlas Mathlib. The retained module
compiles without the lemma and keeps the original `Xt`, `rhoT`, theorem statements and proofs.
GPT-6.1 Sol medium made this extraction during B14 screening.

```sh
lake build PPTThreeQubit
```
