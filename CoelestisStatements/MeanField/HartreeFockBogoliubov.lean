import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-!
# MF-11 · Pure Hartree–Fock–Bogoliubov generalized densities

In a finite orthonormal one-particle basis, a zero-temperature pure fermionic quasifree
state is represented at the matrix level by a projection on the doubled particle–hole basis.
For the normal density `ρ` and pairing tensor `κ` assume `ρᴴ = ρ` and `κᵀ = -κ`.
The generalized density is `R = [[ρ, κ], [κᴴ, 1 - ρᵀ]]`. Hermiticity of `ρ` makes
`ρᵀ` the entrywise conjugate of `ρ`. The theorem characterizes the projection condition
in terms of the two independent blocks. Within this projection class, the normal density is
idempotent exactly in the unpaired Hartree–Fock limit.

The Fock-space correspondence between pure quasifree states and these projections
(Bach, Lieb and Solovej, 1994, Theorem 2.6) supplies the physical interpretation.
The statements work at the density-matrix level and do not establish this correspondence,
the energy functional, or its minimization.
-/

namespace Coelestis.MeanField

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized one-particle density in the particle–hole basis. -/
def hfbDensity (ρ κ : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks ρ κ κᴴ (1 - ρᵀ)

/-- **MF-11.1.** The two independent block equations characterize a pure HFB projection. -/
theorem hfbDensity_projection_iff (ρ κ : Matrix ι ι ℂ)
    (hρ : ρ.IsHermitian) (hκ : κᵀ = -κ) :
    ((hfbDensity ρ κ).IsHermitian ∧ hfbDensity ρ κ * hfbDensity ρ κ = hfbDensity ρ κ) ↔
      ρ * ρ + κ * κᴴ = ρ ∧ ρ * κ = κ * ρᵀ := by
  sorry

/-- **MF-11.2.** In a pure HFB projection, the normal density is idempotent iff pairing vanishes. -/
theorem hfb_normal_idempotent_iff_no_pairing (ρ κ : Matrix ι ι ℂ)
    (hρ : ρ.IsHermitian) (hκ : κᵀ = -κ)
    (hPure : hfbDensity ρ κ * hfbDensity ρ κ = hfbDensity ρ κ) :
    ρ * ρ = ρ ↔ κ = 0 := by
  sorry

end Coelestis.MeanField
