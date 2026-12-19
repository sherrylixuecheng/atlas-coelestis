import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.Tactic

/-!
# Traction-free lateral boundary of an elliptic torsion shaft (EA-31)

Evaluate the imported Prandtl stress function's shear stresses against
the outward normal direction of each concentric elliptical level surface.
The axial traction is zero by cancellation. On the physical lateral wall the
normal is a nonzero multiple of that direction, so the boundary condition holds.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion

/-- The axial shear traction of the elliptic Prandtl shaft vanishes along the lateral normal. -/
theorem elliptic_torsion_lateral_traction_zero (μ α a b : ℝ) (x : Fin 3 → ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    (x 0 / a ^ 2) * pd (ellipPhi μ α a b) 1 x -
      (x 1 / b ^ 2) * pd (ellipPhi μ α a b) 0 x = 0 := by
  unfold ellipPhi
  simp (disch := fun_prop) [pd_mul, pd_const, pd_sq, pd_sub', pd_add', pd_coord,
    pd_neg', div_eq_mul_inv]
  ring

end Coelestis.Elasticity
