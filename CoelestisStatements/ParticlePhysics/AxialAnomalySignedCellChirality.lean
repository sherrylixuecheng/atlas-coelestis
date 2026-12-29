import CoelestisStatements.ParticlePhysics.AxialAnomalySignedT4Closure
import CoelestisStatements.ParticlePhysics.AxialAnomalyCellChirality

/-!
# Chirality of the full smooth four-torus zero modes at nonzero signed flux · PP-68

The two rectangular magnetic planes have positive periods and nonzero signed integer fluxes
`n₁` and `n₂`. On the four-component cell `L²` space, every zero mode of the closed full smooth
Dirac graph is an eigenvector of the cell chirality with eigenvalue `sign (n₁ n₂)`. The cell
chirality acts on the entire space as in PP-64.1. This eigenvalue claim concerns its action on
the Dirac zero modes. The planar zero-mode chiralities multiply under the tensor embedding.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

/-- Every zero mode of the closed full smooth Dirac graph has the product of the flux signs. -/
theorem fullSmoothDirac4_zero_mode_signed_chirality
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂)
    (u : CellL2Four L₀ L₁ L₂ L₃)
    (hMode : (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃
      (dirac4Field K₁ K₂))) :
    cellChirality4 L₀ L₁ L₂ L₃ u = ((n₁ * n₂).sign : ℂ) • u := by
  sorry

end Coelestis.ParticlePhysics
