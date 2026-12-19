import Coelestis.QuantumFieldTheory.MasslessSpinLittleGroup

open Coelestis.QuantumFieldTheory


open Matrix MatrixGroups

example (z : ℂ) : (!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
    spinNullMomentum * (!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
    spinNullMomentum := by
  let A : SL(2, ℂ) := .mk !![1, z; 0, 1] (by simp [Matrix.det_fin_two_of])
  change A.val * spinNullMomentum * A.valᴴ = spinNullMomentum
  exact (spinNullMomentum_stabilizer_iff A).2 (by simp [A])
