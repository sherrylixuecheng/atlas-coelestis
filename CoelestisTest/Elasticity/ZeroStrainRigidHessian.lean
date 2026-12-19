import Coelestis.Elasticity.ZeroStrainRigidHessian

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn

private theorem pd_coord (i j : Fin 2) (x : Fin 2 → ℝ) :
    pd (fun y => y i) j x = if i = j then 1 else 0 := by
  let p : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change fderiv ℝ p x (Pi.single j 1) = _
  rw [p.fderiv]
  simp [p, Pi.single_apply]

private theorem pd_neg (f : (Fin 2 → ℝ) → ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    pd (fun y => -f y) j x = -pd f j x := by
  change fderiv ℝ (-f) x _ = _
  simp [pd, fderiv_neg]

private def rotation (i : Fin 2) : (Fin 2 → ℝ) → ℝ :=
  if i = 0 then fun x => -x 1 else fun x => x 0

private theorem rotation_smooth (i : Fin 2) : ContDiff ℝ 2 (rotation i) := by
  unfold rotation
  split <;> fun_prop

private theorem rotation_strain (i j : Fin 2) (x : Fin 2 → ℝ) :
    pd (rotation i) j x + pd (rotation j) i x = 0 := by
  fin_cases i <;> fin_cases j <;> simp [rotation, pd_neg, pd_coord]

/-- A planar rigid rotation has nonzero gradient and zero Hessian. -/
example : pd (rotation 0) 1 0 = -1 := by
  simp [rotation, pd_neg, pd_coord]

example (i j k : Fin 2) (x : Fin 2 → ℝ) : pd (pd (rotation i) j) k x = 0 :=
  zero_strain_component_hessian rotation rotation_smooth rotation_strain i j k x

end Coelestis.Elasticity
