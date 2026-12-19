import CoelestisStatements.Elasticity.AiryStressFunction
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Airy stress function: pure shear

The stress function `φ(x, y) = x y` is smooth, so with `E = 1`, `ν = 0` it satisfies all
hypotheses of `airy_planeStrain_compatible_iff_biharmonic` together. Known answers: its Airy shear
stress is the constant `−1` (pure shear), and the plane-strain compliances at `E = 1`, `ν = 0`
are `a = 1`, `b = 0`.
-/

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity LeanSolid.Math LeanSolid.Plane.Airy

/-- Non-vacuity: material constants in range and a `C⁴` stress function. -/
example :
    (0 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧
      ContDiff ℝ 4 (fun y : LeanSolid.Math.Vector 2 => y 0 * y 1) := by
  refine ⟨one_pos, by norm_num, by norm_num, ?_⟩
  fun_prop

/-- Known answer: `φ = x y` gives the uniform shear stress `σ_xy = −1`. -/
example (y : LeanSolid.Math.Vector 2) :
    shearStress (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1) y = -1 := by
  have hFirst : partialDeriv (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1) 0 =
      fun z => z 1 := by
    rw [partial_mul (by fun_prop) (by fun_prop)]
    funext z
    simp [partial_coord]
  simp only [shearStress, hFirst, partial_coord]
  simp

/-- Known answer: plane-strain compliances at `E = 1`, `ν = 0`. -/
example : planeStrainComplianceA 1 0 = 1 ∧ planeStrainComplianceB 1 0 = 0 := by
  norm_num [planeStrainComplianceA, planeStrainComplianceB]

end CoelestisTest.Elasticity
