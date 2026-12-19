import Coelestis.DFT.MullerFunctional

/-!
# Tests for the finite Müller functional

A single occupied orbital is a positive semidefinite idempotent density matrix.
Its Müller energy is the one-body energy when the two-body integrals vanish.
-/

namespace Coelestis.DFT.Test

open Matrix
open scoped ComplexOrder

example : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef ∧
    (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 1 :=
  ⟨Matrix.PosSemidef.one, mul_one 1⟩

example : mullerEnergy (3 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 1 = 3 := by
  rw [mullerEnergy_eq_hfEnergy_of_projection _ _ Matrix.PosSemidef.one (mul_one 1)]
  norm_num [QM.ManyBody.hfEnergy, QM.ManyBody.pairForm, Fin.sum_univ_one, Matrix.one_apply]

end Coelestis.DFT.Test
