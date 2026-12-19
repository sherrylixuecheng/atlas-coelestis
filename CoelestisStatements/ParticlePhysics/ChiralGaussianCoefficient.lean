import CoelestisStatements.ParticlePhysics.ChiralTrace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# PP-10 · Free Gaussian normalization of the quadratic chiral coefficient

The four-dimensional free momentum integral, with Fourier normalization
(2π)⁻⁴, equals (16π²t²)⁻¹ at positive regulator time t. Its product with the
quadratic insertion t²/2 and the chiral spin trace gives the stated
finite Pfaffian coefficient. This is a free-symbol calculation. Establishing
that the interacting regulated Dirac trace has this local coefficient
requires heat-kernel or pseudodifferential estimates.
-/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics
open MeasureTheory

/-- Free four-dimensional diagonal heat-kernel density. -/
noncomputable def chiralFreeHeatDensity (t : ℝ) : ℝ :=
  (∫ p : Fin 4 → ℝ, ∏ μ : Fin 4, Real.exp (-t * (p μ) ^ 2)) / (2 * Real.pi) ^ 4

/-- Exact Gaussian density for the four independent momentum coordinates. -/
theorem chiral_free_heat_density (t : ℝ) (ht : 0 < t) :
    chiralFreeHeatDensity t = 1 / (16 * Real.pi ^ 2 * t ^ 2) := by
  sorry

/-- Regulator-time cancellation in the quadratic chiral term. -/
theorem chiral_quadratic_gaussian_coefficient (t : ℝ) (ht : 0 < t)
    (f01 f02 f03 f12 f13 f23 : ℂ) :
    (↑((chiralFreeHeatDensity t * (t ^ 2 / 2) : ℝ)) : ℂ) *
        chiralSpinTrace (fieldStrengthClifford f01 f02 f03 f12 f13 f23 ^ 2) =
      -Complex.I * (f01 * f23 - f02 * f13 + f03 * f12) /
        (4 * (Real.pi : ℂ) ^ 2) := by
  sorry

end Coelestis.ParticlePhysics
