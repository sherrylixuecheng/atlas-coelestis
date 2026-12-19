import Mathlib

/-!
# Curl of classical Euler and vorticity stretching (FL-07)

At a point in three dimensions, take a classical velocity gradient and
symmetric mixed spatial derivatives of velocity and pressure. Differentiating
the Euler momentum equation gives the supplied gradient equation. Its
antisymmetric part yields the material vorticity stretching equation
Dω/Dt = (∇u)ω for incompressible flow. The theorem works at the level
of differentiable jets. Global existence and vortex-line topology are separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Matrix
open scoped BigOperators Matrix

/-- Curl of a vector field from its Cartesian gradient (rows are components). -/
noncomputable def cartesianCurl (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

/-- The material curl derivative of an incompressible Euler jet is vorticity stretching. -/
theorem euler_material_curl_stretching
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j))
    (hDiv : A.trace = 0) :
    cartesianCurl (At + Matrix.of (fun i j => ∑ k, u k * H i j k)) =
      A.mulVec (cartesianCurl A) := by
  sorry

end Coelestis.ContinuumMechanics
