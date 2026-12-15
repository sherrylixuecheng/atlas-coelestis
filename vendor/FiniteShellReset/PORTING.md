# FiniteShellReset import

[Apsiape/work-price-of-letting-go](https://github.com/Apsiape/work-price-of-letting-go/tree/2e28da68a85cbeb699cd058b4623c04fea492799), MIT, release [`v1.1.0`](https://github.com/Apsiape/work-price-of-letting-go/releases/tag/v1.1.0), upstream Lean `v4.30.0`.

Lean files were copied byte for byte. The selected declaration module is `Reset`. Other copied Lean modules form its transitive header dependency closure.

- `verification/parts/law/lean/Reset.lean` → `Reset.lean`

The initialized states have memory x, stock shell j, microstate z and an excited battery. The given assignment resets memory to zero and preserves shell plus battery excitation energy for j ≤ J. For positive K it is injective on valid initialized states. This selection concerns the explicit finite-shell assignment. A full unitary extension and an operational work bound lie outside the result. Human scientific review pending.

The pinned RIGHTS.md grants the MIT option for verification artifacts. The duplicate FullReset module is represented by SM-27.1.
