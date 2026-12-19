import Coelestis.ContinuumMechanics.MaterialJacobian

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics Matrix

example (t : ℝ) : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ).det) 0 t := by
  have h := material_jacobian_hasDerivAt (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 t
    (fun i j => by simpa using (hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)))
  simpa using h

example : (1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Matrix.det_one

end CoelestisTest.ContinuumMechanics
