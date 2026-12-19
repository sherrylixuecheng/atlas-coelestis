import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Planar material Jacobian evolution (FL-47)

At a fixed material point, the planar deformation gradient F is differentiable
entry by entry, with the linearized flow equation F′ = LF, where L is the spatial
velocity gradient along the trajectory. The product rule on the two determinant
terms yields (det F)′ = tr(L) det F. Neither invertibility nor a separately
prescribed evolution of det F is required. The linearized flow equation is supplied.
-/

namespace Coelestis.ContinuumMechanics

/-- The signed planar volume Jacobian obeys the divergence evolution law. -/
theorem planar_material_jacobian_derivative (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (L : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (hflow : ∀ i j, HasDerivAt (fun u ↦ F u i j) ((L * F t) i j) t) :
    HasDerivAt (fun u ↦ (F u).det) ((L 0 0 + L 1 1) * (F t).det) t := by
  sorry

end Coelestis.ContinuumMechanics
