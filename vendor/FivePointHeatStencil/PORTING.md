### FL-32 · FivePointHeatStencil

[xiaomi-17t-pro-lab v3.1.0](https://github.com/0thernes/xiaomi-17t-pro-lab/releases/tag/v3.1.0), commit `1d8a87126258fa7691715ed753ee7a4f0609cc28`, MIT proof code, upstream Lean v4.35.0. The selected Lean files are byte-identical to the pinned upstream files.

Single integer-scaled explicit five-point anisotropic heat step. At a uniform input the numerator is D times the constant. With rx,ry≥0 and 2(rx+ry)≤D, the numerator lies between D times the local extrema. Positive D is required for normalized temperature. The scope is one local update. Human scientific review pending.

The MIT grant covers the first-party Lean proof code. The original NOTICE and both third-party attributions preserve the documented scopes.

- Required module dependency · [`lean/XiaomiLabProofs/Spec.lean`](https://github.com/0thernes/xiaomi-17t-pro-lab/blob/1d8a87126258fa7691715ed753ee7a4f0609cc28/lean/XiaomiLabProofs/Spec.lean) → `XiaomiLabProofs/Spec.lean` · SHA-256 `dd26284ed4260cf3766c8debc66d1ce1bcbeddbdac8939534615e414a9a3c3a0`.
- Selected declarations · [`lean/XiaomiLabProofs/ThermalFdtd.lean`](https://github.com/0thernes/xiaomi-17t-pro-lab/blob/1d8a87126258fa7691715ed753ee7a4f0609cc28/lean/XiaomiLabProofs/ThermalFdtd.lean) → `XiaomiLabProofs/ThermalFdtd.lean` · SHA-256 `699dbfe41cb235c28a204b085fcb452dae3f945951e687bee6e155577b2934c3`.
