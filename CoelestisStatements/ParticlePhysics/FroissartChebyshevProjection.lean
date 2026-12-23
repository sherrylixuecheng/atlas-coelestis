import CoelestisStatements.AdvancedQuantum.OpticalTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# PP-21 · From Chebyshev coefficients to the scattering partial waves

Define absorptive partial waves by Legendre projection with the convention
that the reconstructed amplitude has weights (2l+1). Orthogonality
removes all Chebyshev modes of degree below (l). The interval projection
is bounded by the uniform error of a polynomial approximant; therefore
geometric Chebyshev coefficients give geometric decay of the actual
Legendre projections, with the same ratio. The Chebyshev expansion and
its geometric majorant are hypotheses. Analyticity and polynomial
boundedness for the physical amplitude, energy-dependent normalization
and the sharp high-energy cross-section claims require further arguments.
-/

set_option autoImplicit false
open Polynomial Polynomial.Chebyshev Set Filter
open Coelestis.AdvancedQuantum

namespace Coelestis.ParticlePhysics

/-- Coefficient for the Legendre expansion with weights (2l+1). -/
noncomputable def froissartLegendreProjection (F : ℝ → ℝ) (l : ℕ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, F x * legendreP l x) / 2

/-- Legendre projection only sees the residual after a lower-degree
approximation, and its norm is bounded by that residual's uniform norm. -/
theorem froissart_projection_of_polynomial_error
    (F : ℝ → ℝ) (hF : Continuous F) (l : ℕ)
    (p : ℝ[X]) (hp : p.natDegree < l) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x ∈ Icc (-1 : ℝ) 1, |F x - p.eval x| ≤ ε) :
    |froissartLegendreProjection F l| ≤ ε := by
  sorry

/-- Geometric Chebyshev decay controls every positive-index Legendre
projection, without identifying the two sequences of coefficients. -/
theorem froissart_projection_of_chebyshev_series
    (F : ℝ → ℝ) (hF : Continuous F) (c : ℕ → ℝ)
    (M q : ℝ) (hM : 0 ≤ M) (hq : 0 ≤ q) (hqOne : q < 1)
    (hCoeff : ∀ n, |c n| ≤ M * q ^ n)
    (hSeries : ∀ x ∈ Icc (-1 : ℝ) 1, F x =
      ∑' n : ℕ, c n * (T ℝ (n : ℤ)).eval x)
    (l : ℕ) (hl : 0 < l) :
    |froissartLegendreProjection F l| ≤ M * q ^ l / (1 - q) := by
  sorry

end Coelestis.ParticlePhysics
