import CoelestisStatements.AMOPhysics.HydrogenRungeLenzSecondShell
import Mathlib.Tactic

/-!
# AM-03 nonzero Runge–Lenz transition

For an attractive atom with unit mass and Coulomb coupling, evaluate the
2s-to-2pₓ action one Bohr radius from the nucleus on the x-axis.
-/

set_option autoImplicit false

open QuantumMechanics Constants

namespace CoelestisTest.AMOPhysics

open Coelestis.AMOPhysics

private noncomputable def unitHydrogen : HydrogenAtom 3 where
  m := 1
  hm := zero_lt_one
  potential := fun x => -‖x‖⁻¹
  k := 1
  coulomb_potential := by simp

private noncomputable def firstAxis : Space 3 :=
  (ℏ : ℝ) ^ 2 • Space.basis (0 : Fin 3)

private theorem firstAxis_norm : ‖firstAxis‖ = (ℏ : ℝ) ^ 2 := by
  rw [firstAxis, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Space.basis.orthonormal.norm_eq_one, mul_one]

example :
    hydrogenRungeLenzDifferential unitHydrogen 0 (hydrogenSecondShellFunction unitHydrogen (1, 0))
      firstAxis = ((Real.exp (-(1 / 2 : ℝ)) / 2 : ℝ) : ℂ) := by
  have hOff : firstAxis ≠ 0 := norm_pos_iff.mp (by rw [firstAxis_norm]; exact sq_pos_of_pos ℏ_pos)
  have h := hydrogen_runge_lenz_second_shell_action unitHydrogen 0 (1, 0) hOff
  have hα : hydrogenShellAlpha unitHydrogen = ((ℏ : ℝ) ^ 2)⁻¹ := by simp [hydrogenShellAlpha, unitHydrogen]
  have hCoord : firstAxis 0 = (ℏ : ℝ) ^ 2 := by simp [firstAxis, Space.smul_apply]
  have hP : hydrogenSecondP unitHydrogen 0 firstAxis = Real.exp (-(1 / 2 : ℝ)) := by
    rw [hydrogenSecondP, hα, hCoord, firstAxis_norm, inv_mul_cancel₀ (pow_ne_zero _ ℏ_ne_zero), one_mul]
    congr 1
    field_simp [ℏ_ne_zero] <;> ring
  rw [h]
  have hm : unitHydrogen.m = 1 := rfl
  have hk : unitHydrogen.k = 1 := rfl
  simp [hydrogenSecondShellFunction, hydrogenSecondShellSwap, hP, hm, hk,
    smul_ite, Finset.sum_ite_eq', Complex.real_smul, div_eq_mul_inv, mul_comm]

example : Module.finrank ℂ (hydrogenSecondShell unitHydrogen) = 4 :=
  (hydrogen_second_shell_dimension unitHydrogen zero_lt_one).2

end CoelestisTest.AMOPhysics
