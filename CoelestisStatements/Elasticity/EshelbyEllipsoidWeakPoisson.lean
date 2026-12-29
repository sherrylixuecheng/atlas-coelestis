import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorHarmonic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# EA-14 · Distributional Poisson equation of the confocal ellipsoid potential

For positive semiaxes, the normalized scalar confocal potential has
distributional Laplacian minus the characteristic function of the ellipsoid.
Both integrals are ordinary Bochner integrals against Cartesian volume.
Coordinate lines meet the interface at at most two points, so the
continuous gradient can be integrated by parts across the interface.
The interior and exterior traces of the classical Laplacian give the
volume term.

The scalar confocal model and normalization follow Di Fratta (2016),
Theorem 2.1, equations (2.3)–(2.4). The proof uses the confocal integral
directly. Identification with the Newtonian convolution and elastic
transmission are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The distributional Laplacian of the confocal expression is minus unit
density on the closed ellipsoid, with no term supported on the interface. -/
theorem eshelby_ellipsoid_confocal_weak_poisson (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyEllipsoidConfocalPotential a x *
        ∑ i : Fin 3, fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1)) =
      -(∫ x in {x | eshelbyConfocalLevel a x 0 ≤ 1}, φ x) := by
  sorry

end Coelestis.Elasticity
