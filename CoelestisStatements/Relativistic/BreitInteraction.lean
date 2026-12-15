import CoelestisStatements.Relativistic.DiracSpectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# RQ-07 · Frequency-independent Breit interaction at fixed separation

At a fixed nonzero electron separation vector `d`, write `r = ‖d‖` and `n = d/r`.
On the product of the two Dirac spinor spaces, write `G = ∑ᵢ αᵢ ⊗ αᵢ` and
`N = (α·n) ⊗ (α·n)`. In atomic units the frequency-independent Breit matrix is
`−(G + N)/(2r)`, with Gaunt matrix `−G/r` and static retardation matrix `(G − N)/(2r)`.
These coefficients are the physical input from the static Coulomb-gauge formula. The matrix is
Hermitian, splits into the Gaunt and retardation terms, and is invariant under simultaneous
reversal of the separation and exchange of the two spinor factors.

The proofs use the Hermiticity of the Dirac α matrices, the adjoint and entry formulas for
Kronecker products, and scalar algebra. The result concerns the 16 × 16 spinor matrix at a
single separation, with no continuum operator domain, no-pair projection, frequency limit
from QED, or nonrelativistic reduction.
-/

namespace Coelestis.Relativistic

open Matrix
open scoped Kronecker

local notation "TwoSpinorMatrix" => Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

/-- The direction-independent spinor factor `Σᵢ αᵢ ⊗ αᵢ`. -/
noncomputable def breitGauntFactor : TwoSpinorMatrix :=
  ∑ i, diracAlpha i ⊗ₖ diracAlpha i

/-- Contraction of the Dirac α matrices with the unit separation vector. -/
noncomputable def breitDirection
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i, ((d.val i / ‖d.val‖ : ℝ) : ℂ) • diracAlpha i

/-- The Gaunt coupling `−(α₁·α₂)/r`. -/
noncomputable def gauntInteraction
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : TwoSpinorMatrix :=
  ((-‖d.val‖⁻¹ : ℝ) : ℂ) • breitGauntFactor

/-- The static retardation correction `(α₁·α₂ − (α₁·n)(α₂·n))/(2r)`. -/
noncomputable def staticBreitRetardation
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : TwoSpinorMatrix :=
  (((2 * ‖d.val‖)⁻¹ : ℝ) : ℂ) • (breitGauntFactor - (breitDirection d ⊗ₖ breitDirection d))

/-- The frequency-independent Breit matrix `−(α₁·α₂ + (α₁·n)(α₂·n))/(2r)`. -/
noncomputable def staticBreitInteraction
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : TwoSpinorMatrix :=
  ((-(2 * ‖d.val‖)⁻¹ : ℝ) : ℂ) • (breitGauntFactor + (breitDirection d ⊗ₖ breitDirection d))

/-- The static Breit interaction is the Gaunt coupling plus the static retardation term. -/
theorem staticBreitInteraction_eq_gaunt_add_retardation
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    staticBreitInteraction d = gauntInteraction d + staticBreitRetardation d := by
  sorry

/-- The static Breit matrix is Hermitian. -/
theorem staticBreitInteraction_isHermitian
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    (staticBreitInteraction d).IsHermitian := by
  sorry

/-- Exchanging the electron labels swaps both spinor factors and sends `d` to `−d`. -/
theorem staticBreitInteraction_exchange
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    (staticBreitInteraction ⟨-d.val, neg_ne_zero.mpr d.property⟩).submatrix
      Prod.swap Prod.swap = staticBreitInteraction d := by
  sorry

end Coelestis.Relativistic
