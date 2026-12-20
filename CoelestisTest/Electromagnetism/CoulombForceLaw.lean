import Coelestis.Electromagnetism.CoulombForceLaw

/-!
# Tests for Coulomb's force law (EL-02)

Known answer: the field of a point charge vanishes at its own position under Lean's `x / 0 = 0`
convention, since the displacement is zero. Witness: two unit charges in unit permittivity at
`e₀` and the origin satisfy every hypothesis of the repulsion theorem.
-/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism
open scoped RealInnerProductSpace

/-- Known answer: the displacement, and so the field expression, vanishes at the source. -/
example (q ε0 : ℝ) (r0 : EuclideanSpace ℝ (Fin 3)) : pointChargeField q ε0 r0 r0 = 0 := by
  simp [pointChargeField]

private theorem unit_vector_ne_zero : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
  intro hZero
  have hNorm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  rw [hZero, norm_zero] at hNorm
  exact zero_ne_one hNorm

/-- Non-vacuity: two unit charges at distinct points repel. -/
example : 0 < ⟪coulombForce 1 1 1 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0,
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - 0⟫ :=
  coulombForce_like_charges_repel 1 1 1 _ 0 one_pos unit_vector_ne_zero (by norm_num)

/-- Newton's third law instantiated at the same configuration. -/
example : coulombForce 1 1 1 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 =
    -coulombForce 1 1 1 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
  coulombForce_antisymm 1 1 1 _ 0

end CoelestisTest.Electromagnetism
