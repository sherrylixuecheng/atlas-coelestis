import Coelestis.ParticlePhysics.ChiralTrace

/-! # PP-34 · Checks of the chiral trace in the fixed Lorentz convention -/

set_option autoImplicit false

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

-- The Pfaffian theorem reproduces the direct evaluation above.
example : chiralSpinTrace (fieldStrengthClifford 1 0 0 0 0 1 ^ 2) = -8 * Complex.I := by
  rw [chiralSpinTrace_fieldStrength_sq]
  ring

-- Generic components: the Pfaffian 1·6 - 2·5 + 3·4 = 8 gives -64 i.
example : chiralSpinTrace (fieldStrengthClifford 1 2 3 4 5 6 ^ 2) = -64 * Complex.I := by
  rw [chiralSpinTrace_fieldStrength_sq]
  ring

-- A single insertion has vanishing chiral trace for generic components.
example : chiralSpinTrace (fieldStrengthClifford 1 2 3 4 5 6) = 0 :=
  chiralSpinTrace_fieldStrength 1 2 3 4 5 6

end Coelestis.ParticlePhysics
