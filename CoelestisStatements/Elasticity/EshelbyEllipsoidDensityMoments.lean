import CoelestisStatements.Elasticity.EshelbyWeightedConfocalVolume
import CoelestisStatements.Elasticity.EshelbyNewtonianDensityDerivative
import CoelestisStatements.Elasticity.EshelbyEllipsoidCoulombContinuity

/-!
# EA-14 · Directional derivatives of ellipsoidal Newtonian moments

For positive semiaxes, the ellipsoid interface has zero volume, and the
first two powers of the ellipsoidal deficit give the coordinate-weighted
Newtonian moments by directional differentiation.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- A Newtonian volume potential with a specified density on the ellipsoid. -/
noncomputable def eshelbyEllipsoidDensityPotential (a : Fin 3 → ℝ) (g : Position → ℝ)
    (x : Position) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ y in eshelbyEllipsoidRegion a, g y * ‖x - y‖⁻¹

/-- The ambient ellipsoidal deficit before clipping. -/
noncomputable def eshelbyEllipsoidDeficit (a : Fin 3 → ℝ) (y : Position) : ℝ :=
  eshelbyConfocalDeficit a (ofLp y) 0

/-- The ellipsoid interface has zero volume. -/
theorem eshelby_ellipsoid_interface_measure_zero (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (volume : Measure Position) {y | eshelbyEllipsoidDeficit a y = 0} = 0 := by
  sorry

/-- The first two deficit powers give the coordinate-weighted Newtonian moments by differentiation. -/
theorem eshelby_ellipsoid_density_moment_derivatives (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Position) (i : Fin 3) :
    let P := eshelbyEllipsoidDeficit a
    let c := fun (y : Position) => ofLp y i
    let b := toLp 2 (Pi.single i (1 : ℝ))
    let U := eshelbyEllipsoidDensityPotential a
    HasDerivAt (fun t : ℝ => U P (x + t • b)) (-(2 / a i ^ 2) * U c x) 0 ∧
      HasDerivAt (fun t : ℝ => U (fun y => P y ^ 2) (x + t • b))
        (-(4 / a i ^ 2) * U (fun y => P y * c y) x) 0 ∧
      HasDerivAt (fun t : ℝ => U (fun y => P y * c y) (x + t • b))
        (U P x - (2 / a i ^ 2) * U (fun y => c y ^ 2) x) 0 := by
  sorry

end Coelestis.Elasticity
