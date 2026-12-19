import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# FL-21 · Taylor–Proudman axial invariance

Use Cartesian coordinates with the (z) axis parallel to rotation. At leading
order in the steady inviscid, small Rossby number regime, the geostrophic
balance gives (p_x=fv), (p_y=-fu), (p_z=0) for constant nonzero (f).
Here (p) is the kinematic pressure, with any conservative potential absorbed.
We assume incompressibility, the stated slice differentiability and commutation
of the horizontal mixed pressure partials. Constancy of pressure on axial lines
gives constancy of the horizontal velocities. The mixed pressure identity and
incompressibility give constancy of the vertical velocity.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- A Cartesian geostrophic incompressible flow is invariant along its rotation axis. -/
theorem taylorProudman_axial_invariance (p u v w : ℝ → ℝ → ℝ → ℝ) (f : ℝ)
    (hf : f ≠ 0) (hpz : ∀ x y z, HasDerivAt (p x y) 0 z)
    (hpx : ∀ x y z, deriv (fun a => p a y z) x = f * v x y z)
    (hpy : ∀ x y z, deriv (fun b => p x b z) y = -(f * u x y z))
    (hux : ∀ y z, Differentiable ℝ (fun a => u a y z))
    (hvy : ∀ x z, Differentiable ℝ (fun b => v x b z))
    (hwz : ∀ x y, Differentiable ℝ (w x y))
    (hmixed : ∀ x y z,
      deriv (fun b => deriv (fun a => p a b z) x) y =
        deriv (fun a => deriv (fun b => p a b z) y) x)
    (hdiv : ∀ x y z, deriv (fun a => u a y z) x + deriv (fun b => v x b z) y +
        deriv (w x y) z = 0)
    (x y z z' : ℝ) : u x y z = u x y z' ∧ v x y z = v x y z' ∧ w x y z = w x y z' := by
  sorry

end Coelestis.ContinuumMechanics
