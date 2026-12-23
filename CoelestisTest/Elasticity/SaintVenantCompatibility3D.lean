import Coelestis.Elasticity.SaintVenantCompatibility3D
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for `Elasticity.SaintVenantCompatibility3D`

Non-vacuity: the quadratic displacement `u_i(x) = x_i²`, which has non-constant strain, meets the
`C³` hypothesis, so both headline theorems apply to it. Known answers: values of the Levi-Civita
symbol, and the strain of the identity displacement.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

open LeanSolid.Math LeanSolid.LinearElasticity Coelestis.Elasticity

/-- Quadratic displacement `u_i(x) = x_i²`. -/
private noncomputable def quadDisp (x : LeanSolid.Math.Vector 3) : LeanSolid.Math.Vector 3 :=
  fun i => x i * x i

private theorem quadDisp_contDiff : ∀ i, ContDiff ℝ 3 (fun x => quadDisp x i) := by
  intro i
  unfold quadDisp
  fun_prop

/-- Witness: the hypotheses of the component form hold together for `quadDisp`. -/
example (x : LeanSolid.Math.Vector 3) :
    partialDeriv (partialDeriv (fun y => strainField quadDisp y 0 0) 1) 1 x +
        partialDeriv (partialDeriv (fun y => strainField quadDisp y 1 1) 0) 0 x -
        partialDeriv (partialDeriv (fun y => strainField quadDisp y 0 1) 0) 1 x -
        partialDeriv (partialDeriv (fun y => strainField quadDisp y 0 1) 0) 1 x = 0 :=
  saintVenant_compatibility_3d quadDisp quadDisp_contDiff 0 0 1 1 x

/-- Witness: the incompatibility form applies to `quadDisp`. -/
example (x : LeanSolid.Math.Vector 3) :
    incompatibility3 (fun a b y => strainField quadDisp y a b) 2 2 x = 0 :=
  saintVenant_incompatibility_3d quadDisp quadDisp_contDiff 2 2 x

/-- Known answer: `e_012 = 1`, `e_021 = −1`, `e_001 = 0`. -/
example : leviCivita3 0 1 2 = 1 ∧ leviCivita3 0 2 1 = -1 ∧ leviCivita3 0 0 1 = 0 := by
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [leviCivita3, h0, h1, h2]

/-- Known answer: the identity displacement has unit normal strain `ε_00 = 1`. -/
example (x : LeanSolid.Math.Vector 3) : strainField (fun y => y) x 0 0 = 1 := by
  rw [strainField_apply, partial_coord]
  norm_num

end Coelestis.Elasticity.Test
