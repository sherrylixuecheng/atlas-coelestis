import Coelestis.Relativistic.BreitInteraction

/-!
# Tests for RQ-07 · Frequency-independent Breit interaction

At unit separation along the z axis, the `(0,1),(3,2)` spinor matrix element has
Gaunt value −2, retardation value +1, and full Breit value −1. Both transverse
α matrices contribute to this entry, and the longitudinal α matrix contributes zero.

Non-vacuity: the unit z displacement is a valid nonzero separation, and the three theorems
are applied to it. The Gaunt-plus-retardation split reproduces the full value `−2 + 1 = −1`
from the separately computed entries, and Hermiticity gives the conjugate entry
`(3,2),(0,1)`.
-/

set_option autoImplicit false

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

private theorem gaunt_entry : gauntInteraction separationZ (0, 1) (3, 2) = -2 := by
  norm_num [gauntInteraction, breitGauntFactor, separationZ, norm_unitZ, Matrix.sum_apply,
    Matrix.kronecker_apply, Fin.sum_univ_three, diracAlpha, Complex.I_mul_I]

private theorem retardation_entry : staticBreitRetardation separationZ (0, 1) (3, 2) = 1 := by
  norm_num [staticBreitRetardation, breitGauntFactor, breitDirection, separationZ, norm_unitZ,
    unitZ, Matrix.sum_apply, Matrix.kronecker_apply, Fin.sum_univ_three,
    diracAlpha, Complex.I_mul_I]

private theorem breit_entry : staticBreitInteraction separationZ (0, 1) (3, 2) = -1 := by
  norm_num [staticBreitInteraction, breitGauntFactor, breitDirection, separationZ, norm_unitZ,
    unitZ, Matrix.sum_apply, Matrix.kronecker_apply, Fin.sum_univ_three,
    diracAlpha, Complex.I_mul_I]

/-- Through `staticBreitInteraction_eq_gaunt_add_retardation`: the full entry is the sum of
the Gaunt and retardation entries. -/
example : staticBreitInteraction separationZ (0, 1) (3, 2) = -1 := by
  rw [staticBreitInteraction_eq_gaunt_add_retardation, Matrix.add_apply, gaunt_entry,
    retardation_entry]
  norm_num

/-- Through `staticBreitInteraction_isHermitian`: the transposed entry is the conjugate. -/
example : star (staticBreitInteraction separationZ (3, 2) (0, 1)) = -1 := by
  rw [(staticBreitInteraction_isHermitian separationZ).apply]
  exact breit_entry

/-- Through `staticBreitInteraction_exchange` at the unit separation. -/
example :
    (staticBreitInteraction ⟨-separationZ.val, neg_ne_zero.mpr separationZ.property⟩).submatrix
      Prod.swap Prod.swap (0, 1) (3, 2) = -1 := by
  rw [staticBreitInteraction_exchange]
  exact breit_entry

end Coelestis.Relativistic
