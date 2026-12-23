import Coelestis.Electromagnetism.CubeCentredChargeFlux

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- Arithmetic check only (uses no project definition or theorem): the positivity side
conditions for half-width `1` and `ε₀ = 1`. The theorem witnesses are the next two examples,
which apply `cubeFlux_eq` and `cubeFlux_SI` to the cube `[−1, 1]³`. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos⟩

example : cubeFlux 1 = 4 * Real.pi := cubeFlux_eq 1 one_pos

example : 2 / (4 * Real.pi * 1) * cubeFlux 1 = 2 / 1 :=
  cubeFlux_SI 2 1 1 one_pos one_pos

/-- Known answer: at the centre of the top face of the unit cube the normal field is 1/1² = 1. -/
example : faceIntegrand 1 0 0 = 1 := by
  simp [faceIntegrand]

/-- Known answer: the field component at (0, 0, 1) is 1, and on the bottom face the outward
normal component −E_z(0, 0, −1) is also 1. -/
example : coulombFieldZ 0 0 1 = 1 ∧ -coulombFieldZ 0 0 (-1) = 1 := by
  simp [coulombFieldZ, coulombNorm]

end Coelestis.Electromagnetism
