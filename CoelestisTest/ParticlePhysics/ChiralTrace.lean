import Coelestis.ParticlePhysics.ChiralTrace
import Mathlib.Tactic.Ring

/-! # PP-36 · Checks of the chiral trace in the fixed Lorentz convention -/

namespace Coelestis.ParticlePhysics

open Fermion.Dirac

-- A field with both 01 and 23 plane components gives the nonzero oriented term.
example : chiralSpinTrace (fieldStrengthClifford 1 0 0 0 0 1 ^ 2) = -8 * Complex.I := by
  simp [chiralSpinTrace, fieldStrengthClifford, pow_two, LinearMap.toMatrix_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

-- A single 01 plane has zero chiral trace, even at quadratic order.
example : chiralSpinTrace (fieldStrengthClifford 1 0 0 0 0 0 ^ 2) = 0 := by
  simp [chiralSpinTrace, fieldStrengthClifford, pow_two, LinearMap.toMatrix_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]

end Coelestis.ParticlePhysics
