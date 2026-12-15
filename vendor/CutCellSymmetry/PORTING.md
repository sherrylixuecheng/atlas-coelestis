# CutCellSymmetry import

[Fastaxx/cutcell-symmetry-lean](https://github.com/Fastaxx/cutcell-symmetry-lean/tree/b51b19c15ae81e3736f52258106498b65de992f2), Apache-2.0, release `v1.0.1`, upstream Lean `v4.34.0`.

Selected the six original `LeanVerif/` modules without the umbrella module. All selected Lean source files are byte-preserved.

Finite two-phase cut-cell diffusion with supplied positive volumes, face weights and interface measures, incidence cancellation and uncut moment identities. Both phase conductivities and the interface partition factor are positive. The Green identity yields an equivalent weak steady scheme. Positive definiteness and unique steady solvability assume both phases satisfy the gradient-kernel connectedness condition, a nonempty interface and at least one anchored phase. With both phases unanchored the null modes are the specified constants. The interface Schur form represents harmonic-extension energy and the Dirichlet-to-Neumann pairing. The homogeneous time update has nonincreasing energy for θ ≥ 1/2, nonnegative phase densities, positive step size and a pair of admissible states satisfying the weak step. Geometric realization of the input moments and convergence to a continuum PDE are outside the formalized scope. Human scientific review pending.

Atlas selection, 2026-12-15. Omitted the import-only umbrella `LeanVerif.lean`. The retained modules build directly. No declaration or proof was edited in this selection.
