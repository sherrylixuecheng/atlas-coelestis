import Coelestis.Astrophysics.BondiIsothermalInnerField

/-! Positive physical parameters with sonic radius one give the free-fall
speed coefficient two and the corresponding exact density coefficient. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

private noncomputable def unitSonic : BondiPhysicalParameters :=
  ⟨2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : unitSonic.sonicRadius = 1 := by
  norm_num [unitSonic, BondiPhysicalParameters.sonicRadius]

example :
    Tendsto (fun r : ℝ => Real.sqrt r * bondiPhysicalVelocity unitSonic r) (𝓝[>] 0) (𝓝 2) := by
  simpa [bondiPhysicalVelocity, unitSonic, show Real.sqrt (4 : ℝ) = 2 by norm_num] using
    (bondi_isothermal_physical_inner_field unitSonic bondiMachProfile
      bondiMachProfile_spec).1

example :
    Tendsto (fun r : ℝ => r * Real.sqrt r * bondiPhysicalDensity unitSonic r) (𝓝[>] 0)
      (𝓝 (Real.exp (3 / 2) / 2)) := by
  have h := (bondi_isothermal_physical_inner_field unitSonic bondiMachProfile
      bondiMachProfile_spec).2
  have hCoeff : unitSonic.massFlux /
      (4 * Real.pi * Real.sqrt (2 * unitSonic.G * unitSonic.M)) = Real.exp (3 / 2) / 2 := by
    norm_num [unitSonic, BondiPhysicalParameters.massFlux, isothermalBondiLambda,
      show Real.sqrt (4 : ℝ) = 2 by norm_num]
    field_simp [Real.pi_ne_zero]
  rw [hCoeff] at h
  simpa only [bondiPhysicalDensity] using h

end CoelestisTest.Astrophysics
