# QuantumQueryComplexity

Selected from [v0.2.0](https://github.com/troyjlee/quantum-query-complexity/tree/5a2a60f2d2855a1a5bd178ff56b7c4589179b97b) at commit `5a2a60f2d2855a1a5bd178ff56b7c4589179b97b`. Upstream Lean `v4.35.0-rc2`. Archived licence [Apache-2.0](LICENSE). The 58 selected Lean source files match the upstream release byte for byte. The Atlas package builds the selection with Lean and Mathlib v4.37.0-rc2.

The selected monoid-product closure uses 33 QQC modules. Each has identical source bytes at the release, monoid-product's upstream pin `517ba85eb211232771429804d8583e3f52b9d541`, and quantum-query-problems' upstream pin `194b3f5a8c45eb43015ef85f451d37b61cac4e84`. The Atlas build uses the release tree for all of them.

Targeted build

```sh
lake build QuantumQueryComplexity MonoidProduct
```
