import Coelestis.ClassicalMechanics.HarmonicPhaseArea

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Witness: `m = ω = E = 1` satisfies the area hypotheses; the area is `2π`. -/
example : MeasureTheory.volume (harmonicEnergyRegion 1 1 1) = ENNReal.ofReal (2 * Real.pi) := by
  rw [harmonic_energy_region_volume one_pos one_pos one_pos]
  congr 1
  ring

/-- Known answer: `m = 2`, `ω = 3`, `E = 6` gives area `2π · 6/3 = 4π`. -/
example : MeasureTheory.volume (harmonicEnergyRegion 2 3 6) = ENNReal.ofReal (4 * Real.pi) := by
  rw [harmonic_energy_region_volume (by norm_num) (by norm_num) (by norm_num)]
  congr 1
  ring

/-- Known answer: the action at `(q, p) = (1, 0)` with `m = ω = 1` is `1/2`. -/
example : harmonicAction 1 1 1 0 = 1 / 2 := by
  norm_num [harmonicAction]

/-- Known answer: the equilibrium point lies below every positive energy, and the point
`(q, p) = (2, 0)` with energy `2` lies outside the region `H < 1` for `m = ω = 1`. -/
example (m ω E : ℝ) (hE : 0 < E) : ((0 : ℝ), (0 : ℝ)) ∈ harmonicEnergyRegion m ω E := by
  show (0 : ℝ) ^ 2 / (2 * m) + m * ω ^ 2 * (0 : ℝ) ^ 2 / 2 < E
  simpa using hE

example : ((2 : ℝ), (0 : ℝ)) ∉ harmonicEnergyRegion 1 1 1 := by
  show ¬ ((0 : ℝ) ^ 2 / (2 * 1) + 1 * 1 ^ 2 * (2 : ℝ) ^ 2 / 2 < 1)
  norm_num

/-- Witness for the bracket hypotheses: `m = ω = 1`, `q = 1`. -/
example (p : ℝ) :
    deriv (fun q' => harmonicAngle 1 1 q' p) 1 * deriv (fun p' => harmonicAction 1 1 1 p') p
      - deriv (fun p' => harmonicAngle 1 1 1 p') p
        * deriv (fun q' => harmonicAction 1 1 q' p) 1 = 1 :=
  harmonic_angle_action_bracket (by norm_num) one_ne_zero p

/-- The action on the shell through `(1, 0)` with `m = ω = 1` is `E/ω = 1/2`. -/
example : harmonicAction 1 1 1 0
    = (MeasureTheory.volume (harmonicEnergyRegion 1 1
        ((0 : ℝ) ^ 2 / (2 * 1) + 1 * 1 ^ 2 * (1 : ℝ) ^ 2 / 2))).toReal / (2 * Real.pi) :=
  harmonic_action_eq_area_on_shell one_pos one_pos 1 0 (by norm_num)

end Coelestis.ClassicalMechanics
