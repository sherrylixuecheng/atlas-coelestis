import Coelestis.ContinuumMechanics.EulerVorticityStretching

/-!
# FL-60 · Scope-closed finite three-dimensional Euler jet

The theorem is the finite-dimensional pointwise Euler-jet result registered as
FL-60. Its hypotheses are explicit and it makes no claim about constructing a
flow or a global Euler solution.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Matrix
open scoped BigOperators Matrix

/-- The finite three-dimensional Euler jet identity, scope-closed as FL-60. -/
theorem euler_material_curl_stretching_scope_closed
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j))
    (hDiv : A.trace = 0) :
    cartesianCurl (At + Matrix.of (fun i j => ∑ k, u k * H i j k)) =
      A.mulVec (cartesianCurl A) := by
  exact euler_material_curl_stretching u A At P H hH hP hEuler hDiv

end Coelestis.ContinuumMechanics
