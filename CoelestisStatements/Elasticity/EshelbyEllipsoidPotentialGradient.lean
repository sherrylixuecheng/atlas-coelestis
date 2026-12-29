import CoelestisStatements.Elasticity.EshelbyEllipsoidInteriorPotential
import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Mathlib.Analysis.Asymptotics.Prod

/-!
# EA-76 · Gradient and boundary matching for the ellipsoid confocal integral

The semiaxes are positive and coordinates are along the principal axes.
The normalized confocal integral has lower limit zero on the closed
ellipsoid and the EA-74 unit-level confocal parameter outside. Splitting
the integral into one-dimensional tails gives its joint derivative in
position and cutoff. The lower-limit term vanishes at the confocal root.
At a boundary point the lower limit is bounded by a constant times
the displacement, so its vanishing first-order coefficient gives an
actual Fréchet derivative across the boundary.

The value and derivative match the EA-70 interior expression, and the
exterior gradient tends to that derivative. Identification with the volume
potential and construction of an elastic solution are outside the scope.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The normalized confocal integral with its actual spatial cutoff. -/
noncomputable def eshelbyEllipsoidConfocalPotential (a x : Fin 3 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ s in Ioi (eshelbyExteriorConfocalParameter a x),
    eshelbyConfocalWeight a s * (1 - eshelbyConfocalLevel a x s)

/-- Spatial derivative at fixed cutoff, expressed through the three first confocal tails. -/
noncomputable def eshelbyConfocalTailGradient (a x : Fin 3 → ℝ) (t : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] ℝ :=
  -∑ i : Fin 3, (x i * ∫ s in Ioi t, eshelbyConfocalKernel a i s) •
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)

/-- The actual spatial Fréchet derivative, including at a boundary
point, is the fixed-cutoff gradient evaluated at the spatial cutoff. -/
theorem eshelby_ellipsoid_confocal_hasFDerivAt (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) :
    HasFDerivAt (eshelbyEllipsoidConfocalPotential a)
      (eshelbyConfocalTailGradient a x (eshelbyExteriorConfocalParameter a x)) x := by
  sorry

/-- At the unit level, the confocal potential and its actual derivative
match the interior formula. The exterior derivatives have that same trace. -/
theorem eshelby_ellipsoid_confocal_boundary_match (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1) :
    eshelbyEllipsoidConfocalPotential a x = eshelbyInteriorConfocalPotential a x ∧
    fderiv ℝ (eshelbyEllipsoidConfocalPotential a) x =
      fderiv ℝ (eshelbyInteriorConfocalPotential a) x ∧
    Tendsto (fderiv ℝ (eshelbyEllipsoidConfocalPotential a))
      (𝓝[{y | 1 < eshelbyConfocalLevel a y 0}] x)
      (𝓝 (fderiv ℝ (eshelbyInteriorConfocalPotential a) x)) := by
  sorry

end Coelestis.Elasticity
