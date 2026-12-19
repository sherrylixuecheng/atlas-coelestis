import Coelestis.Intermolecular.HamakerPlates

/-!
# Tests for the Hamaker plate–plate energy (IM-03 extension)

1. **Non-vacuity.** `D = 1 > 0` with `C₆ = ρ₁ = ρ₂ = 1`.
2. **Known answers.** `A(1, 1, 1) = π²`; the plate energy at `D = 1` is `−π/12`; with `D = 2`
   and `ρ = 6` the molecule–half-space energy is `−(π/6)·6/8 = −π/8`.
-/

namespace Coelestis.Intermolecular.Test

open Coelestis.Intermolecular Real

/-- Test 2a: `A = π²` for unit parameters. -/
example : hamakerConstant 1 1 1 = π ^ 2 := by simp [hamakerConstant]

/-- Test 1 + 2b: unit parameters at `D = 1` give `−π/12`. -/
example : halfSpaceEnergyPerArea 1 1 1 1 = -π / 12 := by
  rw [halfSpaceEnergyPerArea_eq 1 1 1 one_pos, hamakerConstant]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp

/-- Test 2c: molecule–half-space energy at `D = 2`, `ρ = 6`. -/
example : moleculeHalfSpaceEnergy 1 6 2 = -π / 8 := by
  rw [moleculeHalfSpaceEnergy_eq 1 6 (by norm_num)]
  ring

end Coelestis.Intermolecular.Test
