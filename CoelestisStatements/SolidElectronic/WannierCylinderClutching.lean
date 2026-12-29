import CoelestisStatements.SolidElectronic.WannierContinuousChernObstruction

/-!
# BS-15 · Rank-one Bloch cylinder gluing from zero Berry flux

A smooth normalized orbital is given on a unit momentum cylinder, with the
two vertical edges related by a smooth unit complex scalar. With the imaginary
part convention for the Berry connection, Stokes' theorem expresses the flux
as the integral of the edge scalar's angular velocity. Integrating that
velocity and fixing its initial phase gives a real phase on the interval.
Zero flux makes its endpoint values equal. The resulting phase correction
glues the orbital to a continuous normalized section of the same line on the
two-torus.

The cylinder gauge construction adapts the matching-matrix approach of
Cornean, Monaco and Teufel, §3, https://arxiv.org/abs/1603.06752.
For the localization dichotomy see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402.
Scope: constructing the cylinder orbital from a Bloch projector, higher rank,
three-dimensional gluing, and analytic regularization are separate steps.
Catalogue parent: BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- Integrating the cylinder's Berry curvature measures the change in seam phase. -/
theorem wannier_cylinder_flux_eq_seam_integral {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (g : ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1)
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hSeam : ∀ i y, u i (1, y) = g y * u i (0, y)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) =
      ∫ y in (0 : ℝ)..1, (conj (g y) * deriv g y).im := by
  sorry

/-- Zero flux removes the rank-one vertical-edge mismatch and gives a torus section. -/
theorem wannier_cylinder_glue_of_zero_flux {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (g : ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1)
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hSeam : ∀ i y, u i (1, y) = g y * u i (0, y))
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0) :
    ∃ (v : ι → C(UnitAddCircle × UnitAddCircle, ℂ)) (θ : ℝ → ℝ),
      Continuous θ ∧ θ 1 = θ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ i,
        v i ((x : UnitAddCircle), (y : UnitAddCircle)) =
          Complex.exp ((-x * θ y : ℝ) * Complex.I) * u i (x, y) := by
  sorry

end Coelestis.SolidElectronic
