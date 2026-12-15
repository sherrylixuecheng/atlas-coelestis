### EL-37 · TorusLatticePhysics

[torus-physics](https://github.com/fiedorowiczsz-eng/torus-physics/tree/8722eac552b24489784fdd8018d066232da1a41b), Apache-2.0, upstream v4.37.0-rc1. Unchanged files, no porting edits.

Selected unchanged from release v2.2.0-audited. On the cubic grid (ZMod N)³, use the same backward-difference divergence in the residual and continuity step. Electric and current edge fields, node charge, and time step Δt are real. Update E to E − Δt J and ρ to ρ − Δt div J. At each node the updated div E − ρ equals its initial value. The selected theorem covers the current contribution and the matched discrete charge step. The coupled Maxwell update with magnetic curl, numerical convergence, and the repository’s other model claims are outside the selection. Human scientific review pending.
