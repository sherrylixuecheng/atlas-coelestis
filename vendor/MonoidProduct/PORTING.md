# MonoidProduct

Selected from [v0.5.0](https://github.com/troyjlee/monoid-product/tree/c93c9497a680a8d37fa620b144c827e8b6108537) at commit `c93c9497a680a8d37fa620b144c827e8b6108537`. Upstream Lean `v4.35.0-rc2`. Archived licence [Apache-2.0](LICENSE). The 12 selected Lean source files match the upstream release byte for byte. The Atlas package builds the selection with Lean and Mathlib v4.37.0-rc2.

The selected monoid-product closure uses 33 QQC modules. Each has identical source bytes at the release, monoid-product's upstream pin `517ba85eb211232771429804d8583e3f52b9d541`, and quantum-query-problems' upstream pin `194b3f5a8c45eb43015ef85f451d37b61cac4e84`. The Atlas build uses the release tree for all of them. The upstream manifest also pins TCSFormalizations at `55d7c9c11ee4240328a71b1ab43d66f27a976da6`. No TCSFormalizations module occurs in the selected transitive import closure.

Targeted build

```sh
lake build QuantumQueryComplexity MonoidProduct
```
