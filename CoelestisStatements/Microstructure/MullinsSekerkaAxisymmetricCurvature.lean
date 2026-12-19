import Mathlib

/-!
# MK-12 · Curvature linearization of an axisymmetric radial graph

Use a meridional angular chart away from the poles. The radial graph
has local jet (s,p,q) for the radius and its first two polar derivatives.
The outward curvature is the sum of the meridional and azimuthal
principal curvatures. Differentiating these expressions at a sphere
gives −(2a+b cot θ+c)/R² for perturbation jet (a,b,c). A supplied
axisymmetric harmonic equation therefore gives the exact curvature
multiplier used in spherical Mullins–Sekerka analysis. Moving-boundary
transport and nonaxisymmetric graphs are separate.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure

/-- Sum of outward principal curvatures for a radial surface of revolution. -/
noncomputable def axisymmetricRadialCurvature (s p q cotθ : ℝ) : ℝ :=
  let W := Real.sqrt (s ^ 2 + p ^ 2)
  (s ^ 2 + 2 * p ^ 2 - s * q) / W ^ 3 + (s - p * cotθ) / (s * W)

/-- First shape derivative for a perturbed sphere in the given angular chart. -/
theorem mullinsSekerka_axisymmetric_curvature_deriv (R a b c cotθ : ℝ) (hR : 0 < R) :
    HasDerivAt (fun t => axisymmetricRadialCurvature
      (R + t * a) (t * b) (t * c) cotθ)
      (-(2 * a + b * cotθ + c) / R ^ 2) 0 := by
  sorry

/-- The angular harmonic equation produces the capillary shape-mode multiplier. -/
theorem mullinsSekerka_axisymmetric_mode_curvature (R a b c cotθ «λ» : ℝ) (hR : 0 < R)
    (hMode : c + cotθ * b = -«λ» * a) :
    HasDerivAt (fun t => axisymmetricRadialCurvature
      (R + t * a) (t * b) (t * c) cotθ)
      ((«λ» - 2) * a / R ^ 2) 0 := by
  sorry

end Coelestis.Microstructure
