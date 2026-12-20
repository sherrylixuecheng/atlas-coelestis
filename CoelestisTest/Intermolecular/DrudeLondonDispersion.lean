import Coelestis.Intermolecular.DrudeLondonDispersion

/-!
# Tests for London dispersion from coupled Drude oscillators (IM-03 extension)

1. **Non-vacuity.** `ħ = ω₀ = α = 1` at `R = 2` satisfy every hypothesis of
   `drude_london_dispersion` (`4 α = 4 ≤ 8 = R³`), and `k = 1/2` is admissible for
   `drudeZeroPointShift_quartic_bound`.
2. **Known answers.** No coupling gives no shift; `C₆ = 3` at `ħ = ω₀ = 1`, `α = 2`;
   the coupled potential at `x₁ = x₂ = 1` equals `κ (1 − k)` from both sides.
-/

namespace Coelestis.Intermolecular.Test

open Coelestis.Intermolecular

/-- Test 1a: the three-dimensional London bound with unit parameters at `R = 2`. -/
example :
    |drudeDispersionEnergy 1 1 1 2 + drudeC6 1 1 1 / 2 ^ 6| ≤ 9 / 4 * 1 * 1 * 1 ^ 4 / 2 ^ 12 :=
  drude_london_dispersion 1 1 1 2 one_pos one_pos one_pos two_pos (by norm_num)

/-- Test 1b: the one-axis bound at the edge `k = 1/2` of its range. -/
example :
    |drudeZeroPointShift 1 1 (1 / 2) + 1 * 1 * (1 / 2) ^ 2 / 8| ≤ 1 * 1 * (1 / 2) ^ 4 / 8 :=
  drudeZeroPointShift_quartic_bound 1 1 (1 / 2) one_pos one_pos
    (le_of_eq (abs_of_pos (by norm_num)))

/-- Test 2a: without coupling the zero-point energy is unchanged. -/
example (hbar ω₀ : ℝ) : drudeZeroPointShift hbar ω₀ 0 = 0 := by
  rw [drudeZeroPointShift, add_zero, sub_zero, Real.sqrt_one]
  ring

/-- Test 2b: `C₆ = (3/4) · 1 · 1 · 2² = 3`. -/
example : drudeC6 1 1 2 = 3 := by
  norm_num [drudeC6]

/-- Test 2c: in-phase displacement `x₁ = x₂ = 1` probes only the stiffness `κ (1 − k)`. -/
example (κ k : ℝ) : κ / 2 * 1 ^ 2 + κ / 2 * 1 ^ 2 - κ * k * 1 * 1 = κ * (1 - k) := by
  rw [coupled_oscillator_normal_modes κ k 1 1]
  ring

end Coelestis.Intermolecular.Test
