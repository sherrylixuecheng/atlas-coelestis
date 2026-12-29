import CoelestisStatements.Electromagnetism.GroundedImageDirichletAssembly
import CoelestisStatements.Electromagnetism.CoulombSphereFluxOffCentre
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# EL-18 · Induced surface charge of grounded plane and sphere images

In the Gaussian convention the Coulomb potential of charge q is
`q / r`. The surface charge is minus the normal derivative of the
potential divided by `4π`, with the unit normal pointing from the
conductor into the physical region. The coordinate plane has normal
`e_i`, and the sphere has radial unit normal `n`.

Differentiating each actual image potential gives the classical local
density, using reflection for the plane and Kelvin inversion for the
sphere. The integral on the actual sphere uses the physical factor
`R²` in the unit-solid-angle measure. The real source is outside and
has zero net spherical flux. The Kelvin image is inside, so the
verified off-centre flux gives the total induced charge.
Catalogue id: EL-18.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Gaussian surface density from the potential and the outward
conductor normal. -/
noncomputable def groundedImageSurfaceCharge (V : 𝔼 → ℝ) (x n : 𝔼) : ℝ :=
  -(deriv (fun t : ℝ => V (x + t • n)) 0) / (4 * Real.pi)

/-- Total induced charge on the actual sphere, integrating the normal
density against the radius-scaled solid-angle element. -/
noncomputable def groundedSphereInducedCharge (c : 𝔼) (R q : ℝ) (y : 𝔼) : ℝ :=
  ∫ n : Metric.sphere (0 : 𝔼) 1, R ^ 2 *
    groundedImageSurfaceCharge (groundedSpherePotential c R q y) (c + R • n.val) n.val
    ∂(volume : Measure 𝔼).toSphere

/-- The actual grounded-plane potential gives the local surface
charge with unit normal into the positive half-space. -/
theorem grounded_plane_image_surface_charge (i : Fin 3) (q : ℝ) {x y : 𝔼}
    (hx : x i = 0) (hy : 0 < y i) :
    groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1) =
      -(q * y i) / (2 * Real.pi * dist x y ^ 3) := by
  sorry

/-- The actual exterior grounded-sphere potential gives the local
surface charge with radial outward unit normal. -/
theorem grounded_sphere_image_surface_charge (c : 𝔼) (R q : ℝ) (y n : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) (hn : ‖n‖ = 1) :
    groundedImageSurfaceCharge (groundedSpherePotential c R q y) (c + R • n) n =
      -(q * (dist y c ^ 2 - R ^ 2)) / (4 * Real.pi * R * dist (c + R • n) y ^ 3) := by
  sorry

/-- The actual spherical surface density is integrable, and its
integral is the signed Kelvin image charge. -/
theorem grounded_sphere_image_total_surface_charge (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) :
    Integrable (fun n : Metric.sphere (0 : 𝔼) 1 => R ^ 2 *
      groundedImageSurfaceCharge (groundedSpherePotential c R q y) (c + R • n.val) n.val)
      (volume : Measure 𝔼).toSphere ∧
    groundedSphereInducedCharge c R q y = -(q * R / dist y c) := by
  sorry

end Coelestis.Electromagnetism
