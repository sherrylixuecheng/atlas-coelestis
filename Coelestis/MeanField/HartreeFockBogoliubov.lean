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

Expand the square by block multiplication. The upper two blocks give the claimed equations.
The lower-left condition follows by adjunction, and the lower-right condition follows by
transposing the normal-density equation and using skew symmetry of the pairing tensor.
The normal density is idempotent precisely when the positive product `κκᴴ` vanishes.
-/

namespace Coelestis.MeanField

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized one-particle density in the particle–hole basis. -/
def hfbDensity (ρ κ : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks ρ κ κᴴ (1 - ρᵀ)

/-- **MF-11.1.** The two independent block equations characterize a pure HFB projection. -/
theorem hfbDensity_projection_iff (ρ κ : Matrix ι ι ℂ)
    (hρ : ρ.IsHermitian) (hκ : κᵀ = -κ) :
    ((hfbDensity ρ κ).IsHermitian ∧ hfbDensity ρ κ * hfbDensity ρ κ = hfbDensity ρ κ) ↔
      ρ * ρ + κ * κᴴ = ρ ∧ ρ * κ = κ * ρᵀ := by
  have hHole : (1 - ρᵀ).IsHermitian := isHermitian_one.sub hρ.transpose
  have hDensity : (hfbDensity ρ κ).IsHermitian :=
    IsHermitian.fromBlocks hρ rfl hHole
  have hPair (h : ρ * κ = κ * ρᵀ) : ρ * κ + κ * (1 - ρᵀ) = κ := by
    rw [mul_sub, mul_one, h]
    abel
  rw [and_iff_right hDensity]
  simp only [hfbDensity, fromBlocks_multiply, fromBlocks_inj]
  constructor
  · rintro ⟨hNormal, hMix, _, _⟩
    refine ⟨hNormal, ?_⟩
    rw [mul_sub, mul_one] at hMix
    apply add_right_cancel (b := κ - κ * ρᵀ)
    rw [hMix]
    abel
  · rintro ⟨hNormal, hMix⟩
    refine ⟨hNormal, hPair hMix, ?_, ?_⟩
    · have h := congrArg Matrix.conjTranspose (hPair hMix)
      simpa only [conjTranspose_add, conjTranspose_mul, hρ.eq, hHole.eq, add_comm]
        using h
    · have h := congrArg Matrix.transpose hNormal
      simp only [transpose_add, transpose_mul, ← conjTranspose_transpose_eq_transpose_conjTranspose,
        hκ, conjTranspose_neg, neg_mul_neg] at h
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      calc
        _ = 1 - ρᵀ - ρᵀ + (ρᵀ * ρᵀ + κᴴ * κ) := by abel
        _ = 1 - ρᵀ := by rw [h]; abel

/-- **MF-11.2.** In a pure HFB projection, the normal density is idempotent iff pairing vanishes. -/
theorem hfb_normal_idempotent_iff_no_pairing (ρ κ : Matrix ι ι ℂ)
    (hρ : ρ.IsHermitian) (hκ : κᵀ = -κ)
    (hPure : hfbDensity ρ κ * hfbDensity ρ κ = hfbDensity ρ κ) :
    ρ * ρ = ρ ↔ κ = 0 := by
  have hNormal := (hfbDensity_projection_iff ρ κ hρ hκ).mp
    ⟨IsHermitian.fromBlocks hρ rfl (isHermitian_one.sub hρ.transpose), hPure⟩
  constructor
  · intro hIdem
    apply self_mul_conjTranspose_eq_zero.mp
    exact add_left_cancel (show ρ + κ * κᴴ = ρ + 0 by simpa [hIdem] using hNormal.1)
  · intro hZero
    simpa [hZero] using hNormal.1

end Coelestis.MeanField
