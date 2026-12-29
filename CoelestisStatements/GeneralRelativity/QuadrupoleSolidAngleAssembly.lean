import CoelestisStatements.GeneralRelativity.QuadrupoleRadiation
import PhyslibAlpha.Mathematics.Geometry.Sphere.Profile

/-!
# GR-09 · Native solid-angle measure for the quadrupole luminosity

Transport the unit-sphere surface measure of the native three-dimensional
Euclidean space to Cartesian propagation directions. The native measure
has mass `4π`, and its normalization gives a probability law with the
exact orthogonal invariance required by the existing TT angular average.

For a symmetric trace-free matrix, the supplied leading-order TT flux
model therefore integrates on the actual native unit sphere to the
quadrupole luminosity. The area scale for radius `r` is `r²`. The proof
uses the native rotation/reflection invariance of the sphere measure,
with the Cartesian orthogonal action realized by an isometry in the
native orthonormal basis. Deriving the flux model from a gravitational
energy law lies outside this scope.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Coelestis.GeneralRelativity

/-- The unit-sphere surface measure divided by `4π`, in Cartesian
direction coordinates. -/
noncomputable def quadrupoleSolidAngleMeasure : Measure QuadrupoleDirection :=
  (Measure.map (fun n : Sphere3.Sph => (Space.equivPi 3) n.1)
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • Sphere3.sphereMeasure)).comap Subtype.val

/-- The concrete normalized solid angle is a probability measure. -/
theorem quadrupole_solid_angle_probability : IsProbabilityMeasure quadrupoleSolidAngleMeasure
 := by
  sorry

/-- The actual normalized native sphere law is invariant under all
Cartesian orthogonal transformations, including reflections. -/
theorem quadrupole_solid_angle_isotropic : QuadrupoleIsotropic quadrupoleSolidAngleMeasure
 := by
  sorry

/-- The supplied leading TT flux model has the standard total power when
integrated with the actual surface measure on the native unit sphere. -/
theorem einstein_quadrupole_power_native_solid_angle :
    ∃ direction : Sphere3.Sph → QuadrupoleDirection,
      (∀ u, (direction u).1 = (Space.equivPi 3) u.1) ∧ Continuous direction ∧
      ∀ (G c r : ℝ), 0 < G → 0 < c → 0 < r →
        ∀ (A : Matrix (Fin 3) (Fin 3) ℝ), Aᵀ = A → Matrix.trace A = 0 →
          r ^ 2 * (∫ u, quadrupoleFlux G c r A (direction u) ∂Sphere3.sphereMeasure) =
            G / (5 * c ^ 5) * Matrix.trace (A * A)
 := by
  sorry

end Coelestis.GeneralRelativity
