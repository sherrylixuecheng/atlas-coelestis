### QI-33 · FrameBus

[frame-bus](https://github.com/Apsiape/frame-bus/tree/a6ed0d1fcdfdd4f1dfc2afea3dab1c35b63bdc42), MIT, upstream v4.30.0. Unchanged files, no porting edits.

Four rebits in a fixed pair ordering, with J=[[0,-1],[1,0]] and K2=J⊗J. Includes the normalization-cleared mixture identity, the parity-operator product, and two commutators with the anchor pair character. Matrix identities only; state positivity, operational conversion rates and arbitrary-size catalysis remain outside this selection. Conceptually related to QI-15 (measurement and recovery operators) and QI-16 (resource convertibility). Human scientific review pending.

The v1.0.1 release places the selected module at `lean/FrameBus/Cores.lean`. Atlas maps the upstream `lean/` prefix to `vendor/FrameBus/`. The original root `LICENSE` grants MIT for `lean/` and `verify/` and CC BY 4.0 for `paper/`. This import copies only `lean/FrameBus/Cores.lean` and the original `LICENSE`. The module builds unchanged on Lean v4.37.0-rc2. The four selected declarations use only `propext`, `Classical.choice` and `Quot.sound`.
