import Coelestis.GeneralRelativity.QuadrupoleRetardedKernelBoundAssembly
import Mathlib.Tactic

/-! # GR-09 · Exact center delay and a finite-radius steady source -/

set_option autoImplicit false

open MeasureTheory Coelestis.GeneralRelativity
open scoped RealInnerProductSpace

private noncomputable def sightline : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ 0

private lemma sightline_norm : ‖sightline‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0

private noncomputable def sourceBall : Set (Fin 3 → ℝ) :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm ⁻¹' Metric.closedBall 0 1

/-- At a center source the exact and directional delays are the observer
radius. This exercises the Euclidean norm in the exact kernel. -/
example : quadrupoleRetardedDistance sightline 3 0 = 3 ∧
    quadrupoleDirectionalDelay sightline 3 0 = 3 := by
  simp [quadrupoleRetardedDistance, quadrupoleDirectionalDelay, norm_smul, sightline_norm]

/-- The constant unit source on an entire unit-radius spatial ball has
purely geometric error. An observer at radius three sees an error in
the normalized source bounded by half the source volume. -/
example :
    |3 * (∫ x in sourceBall, 1 / quadrupoleRetardedDistance sightline 3 x) -
      ∫ _ in sourceBall, (1 : ℝ)| ≤ (volume sourceBall).toReal / 2 := by
  have hK : IsCompact sourceBall :=
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hRadius (x : Fin 3 → ℝ) (hx : x ∈ sourceBall) :
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    have h : WithLp.toLp 2 x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  have h := quadrupole_retarded_kernel_directional_bound (fun _ _ => 1) continuous_const
    sourceBall hK sightline sightline_norm 1 3 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    hRadius (by simp) (fun _ _ => LipschitzWith.const _)
  norm_num at h ⊢
  simpa only [div_eq_mul_inv, one_mul] using h
