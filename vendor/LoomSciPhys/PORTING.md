# LoomSciPhys selection

### CD-39 · LoomSciPhys

[jiyanjiang/loomsciformal v0.50.0](https://github.com/jiyanjiang/loomsciformal/tree/519d5114d908dc0ef8132442c3ede4a4f055b9b0), MIT code, upstream Lean v4.12.0. For complex coupling J, the uniform spin-½ Heisenberg triangle H = J(S_A·S_B + S_B·S_C + S_A·S_C) on the eight-dimensional product basis has four displayed unnormalized quartet vectors with eigenvalue 3J/4 and four displayed doublet vectors with eigenvalue −3J/4; for real J the matrix is Hermitian. The fully polarized quartet vector is the N = 3 triangle instance of the polarized eigenstate in CD-01, whose Hamiltonian −J Σ S_i·S_j has the opposite sign convention (energy −3J/4 there). The eight vectors are not shown to be linearly independent or to span the space, so these eigenvector equations do not by themselves give the full spectrum or the quartet–doublet gap. Human scientific review pending.

The direct HeisenbergDimer import was removed after verifying that the triangle module uses only Mathlib. Complex arithmetic and matrix notation are imported directly. Proof scripts use the current Matrix.smul_mulVec lemma and unfold Function.swap in the finite matrix computations.

- [LoomSciPhys/ThreeSpinHeisenberg.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/ThreeSpinHeisenberg.lean)

The [source patch](source.patch) preserves exact changes. The named declarations passed targeted Atlas Lean builds and the standard-axiom audit. Upstream proof authorship is retained.

### SS-15 · LoomSciPhys

[jiyanjiang/loomsciformal v0.50.0](https://github.com/jiyanjiang/loomsciformal/tree/519d5114d908dc0ef8132442c3ede4a4f055b9b0), MIT code, upstream Lean v4.12.0. The open SSH chain has 2M+2 sites, edge sites 0 and 2M+1 and M interior dimers, with intracell hopping v=0 and intercell hopping w. For w ≠ 0, every single-particle zero mode, and every zero mode in the one-particle Fock sector, vanishes on both sites of each interior dimer. For any w, an occupation-basis state in which each interior dimer is either fully occupied or empty, with arbitrary edge occupations, is annihilated by the second-quantized Hamiltonian. The claims apply at v=0. They do not classify the full many-body kernel, extend to nonzero intracell hopping, or establish a topological phase invariant. SS-14 checks one explicit nine-site SSH zero mode with nonzero alternating hoppings, and CD-15 gives the discrete Zak phase of the periodic SSH band. Human scientific review pending.

The SSH chain uses direct imports of its second-quantization prerequisites. Both selected endpoints import the chain directly. Current Mathlib names replace moved matrix, finite-set and parity lemmas. The source patch records all changes.

- [LoomSciPhys/FockN.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/FockN.lean)
- [LoomSciPhys/SecondQuantization.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SecondQuantization.lean)
- [LoomSciPhys/SecondQuantizationProperties.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SecondQuantizationProperties.lean)
- [LoomSciPhys/SSHChain.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SSHChain.lean)
- [LoomSciPhys/SSHChainGlobalZero.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SSHChainGlobalZero.lean)
- [LoomSciPhys/SSHChainZeroModes.lean](https://github.com/jiyanjiang/loomsciformal/blob/519d5114d908dc0ef8132442c3ede4a4f055b9b0/lean/LoomSciPhys/SSHChainZeroModes.lean)

The [source patch](source.patch) preserves exact changes. The named declarations passed targeted Atlas Lean builds and the standard-axiom audit. Upstream proof authorship is retained.
