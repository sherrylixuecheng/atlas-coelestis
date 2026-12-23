import Coelestis.Elasticity.AiryStressFunction
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Airy stress function: pure shear

The stress function `φ(x, y) = x y` is smooth, so with `E = 1`, `ν = 0` it satisfies all
hypotheses of `airy_planeStrain_compatible_iff_biharmonic` together, and being biharmonic it is
plane-strain compatible. Known answers: its Airy shear
stress is the constant `−1` (pure shear), and the plane-strain compliances at `E = 1`, `ν = 0`
are `a = 1`, `b = 0`.
-/

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity LeanSolid.Math LeanSolid.Plane.Airy

private theorem xy_smooth : ContDiff ℝ 4 (fun y : LeanSolid.Math.Vector 2 => y 0 * y 1) := by
  fun_prop

private theorem xy_d0 : partialDeriv (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1) 0 =
    fun z => z 1 := by
  rw [partial_mul (by fun_prop) (by fun_prop)]
  funext z
  simp [partial_coord]

private theorem xy_d1 : partialDeriv (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1) 1 =
    fun z => z 0 := by
  rw [partial_mul (by fun_prop) (by fun_prop)]
  funext z
  simp [partial_coord]

private theorem coord_d (i j : Fin 2) (hij : i ≠ j) :
    partialDeriv (fun z : LeanSolid.Math.Vector 2 => z i) j = fun _ => 0 := by
  funext z
  simp [partial_coord, Pi.single_apply, hij]

/-- Known answer: `φ = x y` is biharmonic. -/
private theorem xy_biharmonic (x : LeanSolid.Math.Vector 2) :
    airyBilaplacian (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1) x = 0 := by
  simp [airyBilaplacian, xy_d0, xy_d1, coord_d 1 0 (by decide), coord_d 0 1 (by decide),
    partial_const]

/-- Non-vacuity through the theorem: at `E = 1`, `ν = 0` the smooth stress function `x y` satisfies
every hypothesis, and its biharmonicity gives plane-strain compatibility everywhere. -/
example : ∀ x, compatibility
    (strainXX (planeStrainComplianceA 1 0) (planeStrainComplianceB 1 0)
      (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1))
    (strainYY (planeStrainComplianceA 1 0) (planeStrainComplianceB 1 0)
      (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1))
    (strainXY (planeStrainComplianceA 1 0) (planeStrainComplianceB 1 0)
      (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1)) x = 0 :=
  (airy_planeStrain_compatible_iff_biharmonic 1 0 one_pos (by norm_num) (by norm_num) _
    xy_smooth).2 xy_biharmonic

/-- Known answer: `φ = x y` gives the uniform shear stress `σ_xy = −1`. -/
example (y : LeanSolid.Math.Vector 2) :
    shearStress (fun z : LeanSolid.Math.Vector 2 => z 0 * z 1) y = -1 := by
  simp only [shearStress, xy_d0, partial_coord]
  simp

/-- Known answer: plane-strain compliances at `E = 1`, `ν = 0`. -/
example : planeStrainComplianceA 1 0 = 1 ∧ planeStrainComplianceB 1 0 = 0 := by
  norm_num [planeStrainComplianceA, planeStrainComplianceB]

end CoelestisTest.Elasticity
