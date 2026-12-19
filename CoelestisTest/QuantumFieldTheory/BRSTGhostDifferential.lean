import Coelestis.QuantumFieldTheory.BRSTGhostDifferential
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Known nonzero values and square-zero checks for the matrix commutator action. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private def raising : Mat := !![0, 1; 0, 0]
private def lowering : Mat := !![0, 0; 1, 0]
private def diagonal : Mat := !![1, 0; 0, -1]

private theorem raising_lowering : raising * lowering - lowering * raising = diagonal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [raising, lowering, diagonal, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

example : brstGhostD0 (R := ℚ) lowering raising = diagonal :=
  raising_lowering

example : brstGhostD1 (LinearMap.id : Mat →ₗ[ℚ] Mat) raising lowering = diagonal := by
  calc
    _ = ⁅raising, lowering⁆ := by
      simp only [brstGhostD1, LinearMap.id_apply]
      rw [← lie_skew lowering raising]
      abel
    _ = diagonal := raising_lowering

example : brstGhostD1 (brstGhostD0 (R := ℚ) diagonal) raising lowering = 0 :=
  brstGhostD1_D0 diagonal raising lowering

example : brstGhostD2 (brstGhostD1 (LinearMap.id : Mat →ₗ[ℚ] Mat))
    raising lowering diagonal = 0 :=
  brstGhostD2_D1 LinearMap.id raising lowering diagonal

end Coelestis.QuantumFieldTheory
