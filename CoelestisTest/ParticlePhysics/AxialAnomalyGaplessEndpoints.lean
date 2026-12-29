import Coelestis.ParticlePhysics.AxialAnomalyGaplessEndpoints

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.ParticlePhysics

private theorem twoIntegerPhases :
    fluxPhase 1 (2 * Real.pi) 0 = 0 ∧ fluxPhase 1 (2 * Real.pi) 1 = 1 := by
  constructor
  · simp [fluxPhase]
  · unfold fluxPhase
    field_simp [Real.pi_ne_zero]

example :
    Tendsto (regAxialChange 1 (2 * Real.pi) 0 1) (𝓝[>] 0) (𝓝 (-2)) := by
  have h := (regularized_axial_and_vector_change_all_endpoints
    (e := 1) (L := 2 * Real.pi) (by positivity) 0 1).1
  have hLimit : -((1 : ℝ) * (2 * Real.pi) * (1 - 0) / Real.pi) = -2 := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hLimit] at h
  exact h

example :
    Tendsto (fun a => regRightCharge 1 (2 * Real.pi) 0 1 a + regLeftCharge 1 (2 * Real.pi) 0 1 a)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have h := regularized_vector_charge_all_endpoints
    (e := 1) (L := 2 * Real.pi) (by positivity) 0 1
  rw [twoIntegerPhases.1] at h
  simpa using h

example :
    Tendsto (fun a => regRightCharge 1 (2 * Real.pi) 1 1 a - regLeftCharge 1 (2 * Real.pi) 1 1 a)
      (𝓝[>] 0) (𝓝 0) := by
  have h := regularized_vacuum_axial_charge_all_endpoints
    (e := 1) (L := 2 * Real.pi) (by positivity) 1
  rw [twoIntegerPhases.2] at h
  norm_num at h
  exact h

end Coelestis.ParticlePhysics
