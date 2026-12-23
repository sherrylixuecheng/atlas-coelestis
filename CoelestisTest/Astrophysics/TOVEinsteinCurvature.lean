import Coelestis.Astrophysics.TOVEinsteinCurvature

/-! # Tests for AC-10 (`TOVEinsteinCurvature`)

Known answers for the metric mass aspect, regularity of a constant-`B`
(conical) chart with `B = 2`, and a witness for `tov_einstein_mixed_components`
on that chart, where the temporal Einstein component is `-1/2` at `r = 1`. -/
set_option autoImplicit false
namespace Coelestis.Astrophysics

open GravityInLean

example (r : ℝ) : tovMetricMass (fun _ => 1) r = 0 := by simp [tovMetricMass]

/-- Known answer: `B = 2` at `r = 4` gives mass aspect `4/2 · (1 - 1/2) = 1`. -/
example : tovMetricMass (fun _ => 2) 4 = 1 := by norm_num [tovMetricMass]

/-- The chart `A = 1`, `B = 2` is regular at `r = 1`, `θ = π/2`. -/
private theorem tovTest_regular_conical :
    Regular (fun _ => 1) (fun _ => 2) (![0, 1, Real.pi / 2, 0] : Coords 4) := by
  constructor
  · norm_num
  · simp
  · norm_num
  · norm_num
  · exact differentiableAt_const 1
  · simpa using
      (differentiableAt_const (0 : ℝ) : DifferentiableAt ℝ (fun _ : ℝ => 0) 1)
  · exact differentiableAt_const 2

/-- Witness: the curvature theorem applies to a non-flat chart and gives
`G^t_t = -(1 - 1/2) / 1² = -1/2`. -/
example : tovEinsteinMixedDiag (fun _ => 1) (fun _ => 2)
    (![0, 1, Real.pi / 2, 0] : Coords 4) 0 = -1 / 2 := by
  obtain ⟨h0, -⟩ := tov_einstein_mixed_components (fun _ => 1) (fun _ => 2)
    (![0, 1, Real.pi / 2, 0] : Coords 4) tovTest_regular_conical
  rw [h0]
  norm_num

end Coelestis.Astrophysics
