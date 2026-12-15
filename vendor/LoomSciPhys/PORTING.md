# LoomSciPhys selection

### CD-39 · LoomSciPhys

[jiyanjiang/loomsciformal v0.50.0](https://github.com/jiyanjiang/loomsciformal/tree/519d5114d908dc0ef8132442c3ede4a4f055b9b0), MIT code, upstream Lean v4.12.0. Multiplication by the specified matrix acts on each displayed quartet vector by the scalar 3J/4. The four displayed doublet vectors have eigenvalue −3J/4. The resulting matrix equals its conjugate transpose. The selected statements concern the explicit eight-component spin triangle. They do not prove that the displayed vectors form a basis or derive a thermodynamic spectral gap. Human scientific review pending.

The direct HeisenbergDimer import was removed after verifying that the triangle module uses only Mathlib. Complex arithmetic and matrix notation are imported directly. Proof scripts use the current Matrix.smul_mulVec lemma and unfold Function.swap in the finite matrix computations.

- [LoomSciPhys/ThreeSpinHeisenberg.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/ThreeSpinHeisenberg.lean)

The [source patch](source.patch) preserves exact changes. The named declarations passed targeted Atlas Lean builds and the standard-axiom audit. Upstream proof authorship is retained.

### SS-15 · LoomSciPhys

[jiyanjiang/loomsciformal v0.50.0](https://github.com/jiyanjiang/loomsciformal/tree/519d5114d908dc0ef8132442c3ede4a4f055b9b0), MIT code, upstream Lean v4.12.0. Both components on every interior dimer are zero. The one-particle vector vanishes on all interior dimer sites. The second-quantized Hamiltonian annihilates the specified occupation-basis state. The claims apply at v=0. They do not classify the full many-body kernel, extend to nonzero intracell hopping, or establish a topological phase invariant. Human scientific review pending.

The SSH chain uses direct imports of its second-quantization prerequisites. Both selected endpoints import the chain directly. Current Mathlib names replace moved matrix, finite-set and parity lemmas. The source patch records all changes.

- [LoomSciPhys/FockN.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/FockN.lean)
- [LoomSciPhys/SecondQuantization.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SecondQuantization.lean)
- [LoomSciPhys/SecondQuantizationProperties.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SecondQuantizationProperties.lean)
- [LoomSciPhys/SSHChain.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SSHChain.lean)
- [LoomSciPhys/SSHChainGlobalZero.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SSHChainGlobalZero.lean)
- [LoomSciPhys/SSHChainZeroModes.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SSHChainZeroModes.lean)

The [source patch](source.patch) preserves exact changes. The named declarations passed targeted Atlas Lean builds and the standard-axiom audit. Upstream proof authorship is retained.
