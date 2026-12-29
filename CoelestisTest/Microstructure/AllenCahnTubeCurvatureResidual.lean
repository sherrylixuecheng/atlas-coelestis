import Coelestis.Microstructure.AllenCahnTubeCurvatureResidual

/-! The first-order chart and projection hypotheses hold simultaneously
for an actual signed distance to a stationary plane. -/

set_option autoImplicit false

open Filter InnerProductSpace
open scoped Laplacian Topology

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private noncomputable def frame : OrthonormalBasis (Fin 3) ℝ Space :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private noncomputable def planeDistance (z : Space) : ℝ := inner ℝ (frame 0) z

private noncomputable def offsetPoint : Space := (1 / 4 : ℝ) • frame 0

private theorem plane_gradient (z : Space) : gradient planeDistance z = frame 0 := by
  have h : HasGradientAt planeDistance (frame 0) z := by
    change HasFDerivAt (toDual ℝ Space (frame 0)) (toDual ℝ Space (frame 0)) z
    exact (toDual ℝ Space (frame 0)).hasFDerivAt
  exact h.gradient

private theorem plane_offset : planeDistance offsetPoint = 1 / 4 := by
  simp [planeDistance, offsetPoint, real_inner_smul_right,
    frame.norm_eq_one]

private noncomputable def plane_chart :
    AllenCahnPrincipalOffsetChart planeDistance offsetPoint (planeDistance offsetPoint)
      frame (fun _ : Fin 2 => 0) := by
  refine ⟨(fun i q => q • frame i.succ), (fun _ _ => frame 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [plane_offset, zero_smul, zero_add]
    rfl
  · intro i
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (frame i.succ)
  · intro i
    simpa only [zero_smul] using hasDerivAt_const 0 (frame 0)
  · exact fun i => .of_forall fun q => plane_gradient _
  · exact .of_forall fun q => plane_gradient _

private noncomputable def plane_projection :
    AllenCahnMovingNormalProjection (fun p : ℝ × Space => planeDistance p.2) 0 offsetPoint
      (frame 0) (∑ _ : Fin 2, (0 : ℝ)) := by
  refine ⟨(fun _ => 0), (fun _ => frame 0), 0, 0, hasDerivAt_const _ _, hasDerivAt_const _ _,
    rfl, .of_forall (fun _ => frame.norm_eq_one 0), ?_, ?_⟩
  · exact .of_forall fun _ => by
      change 0 + planeDistance offsetPoint • frame 0 = offsetPoint
      rw [plane_offset, zero_add]
      rfl
  · simp

example :
    deriv (fun _ : ℝ => planeDistance offsetPoint) 0 - (Δ planeDistance) offsetPoint = 0 := by
  have hSpace : ContDiffAt ℝ 2 planeDistance offsetPoint :=
    (toDual ℝ Space (frame 0)).contDiff.contDiffAt
  have h := allenCahn_normal_tube_heat_residual (fun p : ℝ × Space => planeDistance p.2)
    0 offsetPoint frame (fun _ : Fin 2 => 0) 1 0 (differentiableAt_const _)
    hSpace plane_projection plane_chart (fun _ => by simp) le_rfl
    (by rw [plane_offset]; norm_num) (by norm_num)
  simpa using h.1

private noncomputable def coord (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem coord_frame (i j : Fin 3) : coord i (frame j) = if j = i then 1 else 0 := by
  simp [coord, frame, EuclideanSpace.basisFun_apply, eq_comm]

private theorem coord_dual (i : Fin 3) : toDual ℝ Space (frame i) = coord i := by
  ext y
  rw [toDual_apply_apply, ← frame.repr_apply_apply]
  rfl

private noncomputable def radialSq (z : Space) : ℝ := (coord 0 z) ^ 2 + (coord 1 z) ^ 2

private noncomputable def shrinkingRadius (t : ℝ) : ℝ := Real.sqrt (1 - 2 * t)

private noncomputable def cylinderDistance (z : ℝ × Space) : ℝ :=
  Real.sqrt (radialSq z.2) - shrinkingRadius z.1

private theorem cylinder_radialSq (z : Space) (R a b : ℝ)
    (ha : coord 0 z = R * a) (hb : coord 1 z = R * b) (hUnit : a ^ 2 + b ^ 2 = 1) :
    radialSq z = R ^ 2 := by
  rw [radialSq, ha, hb]
  calc
    _ = R ^ 2 * (a ^ 2 + b ^ 2) := by ring
    _ = _ := by rw [hUnit, mul_one]

private theorem cylinder_gradient (t : ℝ) (z : Space) (R a b : ℝ) (hR : 0 < R)
    (ha : coord 0 z = R * a) (hb : coord 1 z = R * b) (hUnit : a ^ 2 + b ^ 2 = 1) :
    gradient (fun y => cylinderDistance (t, y)) z = a • frame 0 + b • frame 1 := by
  have hSq : HasFDerivAt radialSq
      ((2 * coord 0 z) • coord 0 + (2 * coord 1 z) • coord 1) z := by
    have h := (((coord 0).hasFDerivAt (x := z)).pow 2).add (((coord 1).hasFDerivAt (x := z)).pow 2)
    change HasFDerivAt radialSq _ z at h
    simpa only [pow_one, Nat.reduceSub, two_nsmul, two_mul] using h
  have hRad := cylinder_radialSq z R a b ha hb hUnit
  have hSqrt := (hSq.sqrt (by rw [hRad]; positivity)).sub_const (shrinkingRadius t)
  have hGrad : HasGradientAt (fun y => cylinderDistance (t, y)) (a • frame 0 + b • frame 1) z := by
    change HasFDerivAt (fun y => cylinderDistance (t, y)) (toDual ℝ Space _) z
    have hDual : toDual ℝ Space (a • frame 0 + b • frame 1) =
        (1 / (2 * Real.sqrt (radialSq z))) •
          ((2 * coord 0 z) • coord 0 + (2 * coord 1 z) • coord 1) := by
      rw [map_add, map_smulₛₗ, map_smulₛₗ, coord_dual, coord_dual, hRad, Real.sqrt_sq hR.le, ha, hb]
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, show starRingEnd ℝ a = a from rfl,
        show starRingEnd ℝ b = b from rfl]
      field_simp [hR.ne']
    rw [hDual]
    exact hSqrt
  exact hGrad.gradient

private noncomputable def cylinderPoint : Space := (5 / 4 : ℝ) • frame 0

private theorem cylinderPoint_sq : radialSq cylinderPoint = (5 / 4 : ℝ) ^ 2 := by
  apply cylinder_radialSq _ _ 1 0 <;> norm_num [cylinderPoint, map_smul, coord_frame]

private theorem cylinderPoint_distance : cylinderDistance (0, cylinderPoint) = 1 / 4 := by
  unfold cylinderDistance shrinkingRadius
  rw [cylinderPoint_sq, Real.sqrt_sq (by norm_num : 0 ≤ (5 / 4 : ℝ))]
  norm_num

private noncomputable def circular (q : ℝ) : Space :=
  Real.cos q • frame 0 + Real.sin q • frame 1

private noncomputable def axial (q : ℝ) : Space := frame 0 + q • frame 2

private noncomputable def cylinderCurvature : Fin 2 → ℝ := ![1, 0]

private noncomputable def cylinder_chart :
    AllenCahnPrincipalOffsetChart (fun y => cylinderDistance (0, y)) cylinderPoint
      (cylinderDistance (0, cylinderPoint)) frame cylinderCurvature := by
  let curves (i : Fin 2) : ℝ → Space := if i = 0 then circular else axial
  let normals (i : Fin 2) : ℝ → Space := if i = 0 then circular else fun _ => frame 0
  have hCircular : HasDerivAt circular (frame 1) 0 := by
    have h :=
      ((Real.hasDerivAt_cos 0).smul_const (frame 0)).add ((Real.hasDerivAt_sin 0).smul_const (frame 1))
    change HasDerivAt circular _ 0 at h
    simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using h
  have hAxial : HasDerivAt axial (frame 2) 0 := by
    unfold axial
    simpa only [axial, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (frame 2)).const_add (frame 0)
  have hAnchor : frame 0 + (1 / 4 : ℝ) • frame 0 = cylinderPoint := by
    rw [cylinderPoint, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, add_smul, one_smul]
  refine ⟨curves, normals, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simpa [curves, normals, circular, axial, cylinderPoint_distance] using hAnchor
  · intro i
    fin_cases i
    · simpa [curves] using hCircular
    · simpa [curves] using hAxial
  · intro i
    fin_cases i
    · simpa [normals, cylinderCurvature] using hCircular
    · simpa [normals, cylinderCurvature] using hasDerivAt_const 0 (frame 0)
  · intro i
    fin_cases i
    · refine .of_forall fun q => ?_
      change gradient (fun y => cylinderDistance (0, y))
          (circular q + cylinderDistance (0, cylinderPoint) • circular q) = circular q
      rw [cylinderPoint_distance]
      apply cylinder_gradient _ _ (5 / 4) _ _ (by norm_num)
      · simp [circular, map_smul, coord_frame]
        ring
      · simp [circular, map_smul, coord_frame]
        ring
      · rw [add_comm, Real.sin_sq_add_cos_sq]
    · refine .of_forall fun q => ?_
      change gradient (fun y => cylinderDistance (0, y))
          (axial q + cylinderDistance (0, cylinderPoint) • frame 0) = frame 0
      rw [cylinderPoint_distance]
      simpa only [one_smul, zero_smul, add_zero] using
        cylinder_gradient 0 (axial q + (1 / 4 : ℝ) • frame 0) (5 / 4) 1 0
          (by norm_num) (by norm_num [axial, map_smul, coord_frame])
          (by norm_num [axial, map_smul, coord_frame]) (by norm_num)
  · filter_upwards [Ioi_mem_nhds (show -(5 / 4 : ℝ) < 0 by norm_num)] with q hq
    change gradient (fun y => cylinderDistance (0, y)) (cylinderPoint + q • frame 0) = frame 0
    have hqPos : 0 < (5 / 4 : ℝ) + q := by linarith [show -(5 / 4 : ℝ) < q from hq]
    simpa only [one_smul, zero_smul, add_zero] using
      cylinder_gradient 0 (cylinderPoint + q • frame 0) (5 / 4 + q) 1 0 hqPos
        (by simp [cylinderPoint, map_smul, coord_frame])
        (by simp [cylinderPoint, map_smul, coord_frame]) (by norm_num)

private theorem shrinkingRadius_derivative : HasDerivAt shrinkingRadius (-1) 0 := by
  unfold shrinkingRadius
  have h : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) 0 := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 1)
  simpa [shrinkingRadius] using h.sqrt (by norm_num)

private noncomputable def cylinder_projection :
    AllenCahnMovingNormalProjection cylinderDistance 0 cylinderPoint (frame 0)
      (∑ i : Fin 2, cylinderCurvature i) := by
  refine ⟨(fun t => shrinkingRadius t • frame 0), (fun _ => frame 0), (-1 : ℝ) • frame 0, 0,
    shrinkingRadius_derivative.smul_const _, hasDerivAt_const _ _, rfl,
    .of_forall (fun _ => frame.norm_eq_one 0), ?_, ?_⟩
  · refine .of_forall fun t => ?_
    dsimp only [cylinderDistance]
    rw [cylinderPoint_sq, Real.sqrt_sq (by norm_num : 0 ≤ (5 / 4 : ℝ)), ← add_smul]
    change (shrinkingRadius t + (5 / 4 - shrinkingRadius t)) • frame 0 = (5 / 4 : ℝ) • frame 0
    congr 1
    ring
  · norm_num [real_inner_smul_right, real_inner_self_eq_norm_sq, frame.norm_eq_one,
      Fin.sum_univ_two, cylinderCurvature]

-- At radius 5/4 around a cylinder of radius 1, the two principal curvatures
-- are 1 and 0. The heat residual at this point is exactly 1/5.
example : deriv (fun q => cylinderDistance (q, cylinderPoint)) 0 -
    (Δ (fun y => cylinderDistance (0, y))) cylinderPoint = 1 / 5 := by
  have hSq : ContDiff ℝ 2 radialSq :=
    (((coord 0).contDiff.pow 2).add ((coord 1).contDiff.pow 2))
  have hSpace : ContDiffAt ℝ 2 (fun y => cylinderDistance (0, y)) cylinderPoint := by
    change ContDiffAt ℝ 2 (fun y => Real.sqrt (radialSq y) - shrinkingRadius 0) cylinderPoint
    exact (hSq.contDiffAt.sqrt (by rw [cylinderPoint_sq]; positivity)).sub contDiffAt_const
  have hTime : DifferentiableAt ℝ (fun q => cylinderDistance (q, cylinderPoint)) 0 := by
    change DifferentiableAt ℝ ((fun _ : ℝ => Real.sqrt (radialSq cylinderPoint)) - shrinkingRadius) 0
    exact (differentiableAt_const _).sub shrinkingRadius_derivative.differentiableAt
  have h := allenCahn_normal_tube_heat_residual cylinderDistance 0 cylinderPoint frame cylinderCurvature
    (1 / 4) 1 hTime hSpace cylinder_projection cylinder_chart (fun i => by
      fin_cases i <;> norm_num [cylinderCurvature]) zero_le_one
    (by rw [cylinderPoint_distance]; norm_num) (by norm_num)
  have hExact := h.1
  norm_num [Fin.sum_univ_two, cylinderCurvature, cylinderPoint_distance] at hExact ⊢
  exact hExact


end CoelestisTest.Microstructure
