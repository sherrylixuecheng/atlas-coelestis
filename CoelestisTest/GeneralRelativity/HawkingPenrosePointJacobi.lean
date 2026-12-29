import Coelestis.GeneralRelativity.HawkingPenrosePointJacobi

/-!
# GR-14 · A flat screen Jacobi column

In one transverse dimension the flat vertex column is the affine
parameter. Its endpoint pairing on the unit interval equals one.
-/

set_option autoImplicit false

open Set Matrix

namespace Coelestis.GeneralRelativity.Test

example : PointScreenJacobiEquation (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1
    (fun t _ ↦ t) (fun _ _ ↦ 1) := by
  intro t _ i
  refine ⟨(hasDerivAt_id t).hasDerivWithinAt, ?_⟩
  simpa using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt

example : vecIndexForm (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1
    (fun t _ ↦ t) (fun _ _ ↦ 1) = 1 := by
  simp [vecIndexForm, dotProduct]

end Coelestis.GeneralRelativity.Test
