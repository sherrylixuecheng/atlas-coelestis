import Coelestis.Elasticity.SaintVenantRigidMotion3D
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# EA-61 · An infinitesimal rotation with translation

The field (1 − x₁, 2 + x₀, 0) on the unit ball has zero actual small
strain and nonzero displacement (1,2,0) at the center.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity Metric

local notation "V₃" => LeanSolid.Math.Vector 3

private def offset : V₃ := ![1, 2, 0]
private def rotation : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
private def rigidExample (x : V₃) : V₃ := offset + rotation.mulVec x

example : (∀ x ∈ ball (0 : V₃) 1, ∀ i j, strainField rigidExample x i j = 0) ∧
    rigidExample 0 0 = 1 ∧ rigidExample 0 1 = 2 := by
  have hSmooth (i : Fin 3) : ContDiffOn ℝ 2 (fun x => rigidExample x i) (ball 0 1) := by
    have hterm (j : Fin 3) : ContDiffOn ℝ 2
        (fun x : V₃ => rotation i j * x j) (ball 0 1) := by
      have hproj : ContDiffOn ℝ 2 (fun x : V₃ => x j) (ball 0 1) :=
        (ContinuousLinearMap.proj j : V₃ →L[ℝ] ℝ).contDiff.contDiffOn
      exact contDiffOn_const.mul hproj
    have hSum : ContDiffOn ℝ 2 (fun x : V₃ => ∑ j : Fin 3, rotation i j * x j)
        (ball 0 1) := ContDiffOn.sum (s := Finset.univ) fun j _ => hterm j
    have hAdd := (contDiffOn_const (c := offset i)).add hSum
    simpa only [rigidExample, Pi.add_apply, Matrix.mulVec, dotProduct] using hAdd
  have hZero (i : Fin 3) : ContDiffOn ℝ 2 (fun _ : V₃ => (0 : V₃) i) (ball 0 1) :=
    contDiffOn_const
  have hStrain := (saintVenant_equal_strain_iff_rigid_motion_3d
    (convex_ball (0 : V₃) 1) isOpen_ball rigidExample (fun _ => 0) hSmooth hZero).mpr
      ⟨offset, rotation, by intro i j; fin_cases i <;> fin_cases j <;> norm_num [rotation],
        fun x _ => sub_zero (rigidExample x)⟩
  refine ⟨fun x hx i j => ?_, ?_, ?_⟩
  · rw [hStrain x hx i j]
    simp [strainField_apply, partialDeriv]
  · norm_num [rigidExample, offset]
  · norm_num [rigidExample, offset]

end Coelestis.Elasticity
