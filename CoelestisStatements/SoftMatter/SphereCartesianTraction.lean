import CoelestisStatements.SoftMatter.SphereStrainStokes
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cartesian Newtonian traction of the sphere strain profile (PS-17)

For the no-slip sphere of radius a, use the PS-17 radial coefficients in
the Cartesian velocity u(x) = A(r) Ex + B(r) (x·Ex)x and pressure
p(x) = η C(r) (x·Ex), with r = |x|. The sphere is stationary and n is its
outward unit normal. We use the smooth extension of the profile near a n
to evaluate the boundary gradient. The calculation holds for any matrix E,
including the symmetric trace-free strain used in the physical model.
No condition on E is needed for the boundary identity itself.

Differentiate the Cartesian velocity along a straight line, using both
vanishing boundary coefficients. Contract the two terms of the symmetric
velocity gradient with n and a test direction d. The pressure cancels the
normal correction. This checks the traction used in the stresslet, without
assuming the normal derivative is the full viscous traction. The exterior
PDE, uniqueness and many-sphere averaging are outside this result.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.SoftMatter

/-- Cartesian velocity projected onto a fixed vector d. -/
noncomputable def sphereCartesianVelocity (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (d x : Fin 3 → ℝ) : ℝ :=
  let r := Real.sqrt (x ⬝ᵥ x)
  sphereStrainA a r * (d ⬝ᵥ (E *ᵥ x)) +
    sphereStrainB a r * (x ⬝ᵥ (E *ᵥ x)) * (d ⬝ᵥ x)

/-- Projection of the full Newtonian stress tensor applied to the normal. -/
noncomputable def sphereCartesianTraction (a η : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (n d : Fin 3 → ℝ) : ℝ :=
  let x := a • n
  η * (deriv (fun t : ℝ => sphereCartesianVelocity a E d (x + t • n)) 0 +
    deriv (fun t : ℝ => sphereCartesianVelocity a E n (x + t • d)) 0) -
    η * sphereStrainC a (Real.sqrt (x ⬝ᵥ x)) * (x ⬝ᵥ (E *ᵥ x)) * (d ⬝ᵥ n)

/-- Cartesian directional gradient and its symmetric Newtonian traction at the wall. -/
theorem sphere_cartesian_traction (a η : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (n d : Fin 3 → ℝ) (ha : 0 < a) (hn : n ⬝ᵥ n = 1) :
    (∀ v : Fin 3 → ℝ, HasDerivAt
      (fun t : ℝ => sphereCartesianVelocity a E d (a • n + t • v))
      (5 * (n ⬝ᵥ v) * (d ⬝ᵥ (E *ᵥ n) - (n ⬝ᵥ (E *ᵥ n)) * (d ⬝ᵥ n))) 0) ∧
    sphereCartesianTraction a η E n d = 5 * η * (d ⬝ᵥ (E *ᵥ n)) := sorry

end Coelestis.SoftMatter
