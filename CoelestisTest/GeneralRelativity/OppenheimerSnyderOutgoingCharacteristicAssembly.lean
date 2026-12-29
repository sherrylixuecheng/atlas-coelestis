import CoelestisStatements.GeneralRelativity.OppenheimerSnyderOutgoingCharacteristicAssembly

/-!
# GR-26 · An attainable central emission threshold

Choose boundary angle π/6 using the Cartesian radius `2 tan(π/12)`. A ray
emitted at phase π/2 first meets the surface at phase 2π/3, at the actual
radius crossing `R = 2M`.
-/

set_option autoImplicit false

open Real Set

namespace Coelestis.GeneralRelativity

example :
    let rc := 2 * tan (π / 12)
    let ηe := π / 2
    let ηb := 2 * π / 3
    (osOutgoingCenterRay 1 ηe ηb) 1 = rc ∧
    osRadius 1 rc (osOutgoingCenterRay 1 ηe ηb 0) = 2 * osMass 1 rc := by
  intro rc ηe ηb
  have hAngle : π / 12 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hZero : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by positivity⟩
  have hUpperAngle : π / 4 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hTanPos := Real.strictMonoOn_tan hZero hAngle (by positivity : 0 < π / 12)
  have hTanUpper := Real.strictMonoOn_tan hAngle hUpperAngle (by linarith [pi_pos] : π / 12 < π / 4)
  rw [tan_zero] at hTanPos
  rw [tan_pi_div_four] at hTanUpper
  have hrc : 0 < rc := by dsimp [rc]; linarith
  have hrc₂ : rc < 2 := by dsimp [rc]; linarith
  have hχ : osBoundaryPolarAngle rc = π / 6 := by
    unfold osBoundaryPolarAngle
    have hHalf : rc / 2 = tan (π / 12) := by dsimp [rc]; ring
    rw [hHalf, Real.arctan_tan hAngle.1 hAngle.2]
    ring
  have hEnd : ηe + osBoundaryPolarAngle rc = ηb := by rw [hχ]; dsimp [ηe, ηb]; ring
  have hRegular : ηe + osBoundaryPolarAngle rc < π := by rw [hEnd]; dsimp [ηb]; linarith [pi_pos]
  have hEmission : 0 ≤ ηe := by dsimp [ηe]; positivity
  have hRay := os_outgoing_center_null_characteristic (am := 1) (by norm_num) hrc hrc₂
    hEmission hRegular
  have hOrder := os_center_ray_arrival_crossing_order (am := 1) (by norm_num) hrc hrc₂
    hEmission hRegular
  have hPoint := congrFun hRay.2.1 (1 : Fin 4)
  change osOutgoingCenterRay 1 ηe (ηe + osBoundaryPolarAngle rc) 1 = rc at hPoint
  rw [hEnd] at hPoint
  have hAt := hOrder.2.1.mpr (show ηe = π - 3 * osBoundaryPolarAngle rc by
    rw [hχ]; dsimp [ηe]; ring)
  change osRadius 1 rc (osOutgoingCenterRay 1 ηe (ηe + osBoundaryPolarAngle rc) 0) =
    2 * osMass 1 rc at hAt
  rw [hEnd] at hAt
  exact ⟨hPoint, hAt⟩

end Coelestis.GeneralRelativity
