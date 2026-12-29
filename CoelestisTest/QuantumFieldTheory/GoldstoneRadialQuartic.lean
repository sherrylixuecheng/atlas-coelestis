import CoelestisStatements.QuantumFieldTheory.GoldstoneRadialQuartic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! QF-11 · Two flat directions and positive radial curvature in three real coordinates. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped RealInnerProductSpace InnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private noncomputable def vacuum : Space := WithLp.toLp 2 ![2, 0, 0]
private noncomputable def radial : Space := WithLp.toLp 2 ![1, 0, 0]
private noncomputable def tangent : Space := WithLp.toLp 2 ![0, 1, 0]

private theorem vacuum_squared_norm : ‖vacuum‖ ^ 2 = (2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [vacuum, Fin.sum_univ_three]

private theorem vacuum_nonzero : vacuum ≠ 0 := by
  intro h
  have hFirst := congrArg (fun x : Space => x 0) h
  norm_num [vacuum] at hFirst

example : fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic 3 2)) vacuum radial radial = 96 := by
  rw [goldstone_radial_quartic_hessian 3 2 vacuum radial radial vacuum_squared_norm]
  norm_num [vacuum, radial, PiLp.inner_apply, Fin.sum_univ_three]

example : fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic 3 2)) vacuum tangent = 0 := by
  apply (goldstone_radial_quartic_kernel (by norm_num : 0 < (3 : ℝ)) vacuum tangent
    vacuum_squared_norm vacuum_nonzero).2
  rw [LinearMap.mem_ker]
  change ⟪vacuum, tangent⟫_ℝ = 0
  norm_num [vacuum, tangent, PiLp.inner_apply, Fin.sum_univ_three]

example : Module.finrank ℝ
    (LinearMap.ker (fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic 3 2)) vacuum).toLinearMap) = 2 := by
  have h := goldstone_radial_quartic_nullity (by norm_num : 0 < (3 : ℝ)) vacuum
    vacuum_squared_norm vacuum_nonzero
  rw [finrank_euclideanSpace_fin] at h
  omega

end Coelestis.QuantumFieldTheory
