import Coelestis.Relativistic.BreitInteraction

/-!
# Tests for RQ-07 · Frequency-independent Breit interaction

At unit separation along the z axis, the `(0,1),(3,2)` spinor matrix element has
Gaunt value −2, retardation value +1, and full Breit value −1. Both transverse
α matrices contribute to this entry, and the longitudinal α matrix contributes zero.
-/

namespace Coelestis.Relativistic

open Matrix
open scoped Kronecker

private noncomputable def unitZ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

private theorem norm_unitZ : ‖unitZ‖ = 1 := by
  simp [unitZ, EuclideanSpace.single, PiLp.norm_single]

/-- The unit z displacement witnesses a nonzero physical separation. -/
private noncomputable def separationZ : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0} :=
  ⟨unitZ, by
    intro hz
    have := norm_unitZ
    rw [hz, norm_zero] at this
    exact zero_ne_one this⟩

example : gauntInteraction separationZ (0, 1) (3, 2) = -2 := by
  norm_num [gauntInteraction, breitGauntFactor, separationZ, norm_unitZ, Matrix.sum_apply,
    Matrix.kronecker_apply, Fin.sum_univ_three, diracAlpha, Complex.I_mul_I]

example : staticBreitRetardation separationZ (0, 1) (3, 2) = 1 := by
  norm_num [staticBreitRetardation, breitGauntFactor, breitDirection, separationZ, norm_unitZ,
    unitZ, Matrix.sum_apply, Matrix.kronecker_apply, Fin.sum_univ_three,
    diracAlpha, Complex.I_mul_I]

example : staticBreitInteraction separationZ (0, 1) (3, 2) = -1 := by
  norm_num [staticBreitInteraction, breitGauntFactor, breitDirection, separationZ, norm_unitZ,
    unitZ, Matrix.sum_apply, Matrix.kronecker_apply, Fin.sum_univ_three,
    diracAlpha, Complex.I_mul_I]

end Coelestis.Relativistic
