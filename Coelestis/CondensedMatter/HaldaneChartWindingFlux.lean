import Coelestis.CondensedMatter.HaldaneChartCirclePhase

/-!
# CD-14 · Chart winding to Berry-flux normalization

The equatorial transition phase is equipped with the explicit real lift
`-theta`.  This file converts the lift increment into a Berry-flux proxy and
records the normalized Chern contribution of one chart transition.  The
orientation is explicit, so the result does not assume a complementary valley
flux.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

noncomputable def haldaneChartLiftFlux (a b : ℝ) : ℝ :=
  2 * Real.pi * ((haldaneEquatorPhaseLift b - haldaneEquatorPhaseLift a) /
    (2 * Real.pi))

noncomputable def haldaneChartNormalizedFlux (a b : ℝ) : ℝ :=
  -haldaneChartLiftFlux a b / (2 * Real.pi)

theorem haldane_chart_lift_flux_eq_increment (a b : ℝ) :
    haldaneChartLiftFlux a b =
      haldaneEquatorPhaseLift b - haldaneEquatorPhaseLift a := by
  unfold haldaneChartLiftFlux
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

theorem haldane_chart_lift_flux_one_turn :
    haldaneChartLiftFlux 0 (2 * Real.pi) = -2 * Real.pi := by
  rw [haldane_chart_lift_flux_eq_increment]
  simp [haldaneEquatorPhaseLift]

theorem haldane_chart_normalized_flux_one_turn :
    haldaneChartNormalizedFlux 0 (2 * Real.pi) = 1 := by
  unfold haldaneChartNormalizedFlux
  rw [haldane_chart_lift_flux_one_turn]
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

 theorem haldane_chart_flux_of_phase_increment (a δ : ℝ) :
    haldaneChartLiftFlux a (a + δ) = -δ := by
  rw [haldane_chart_lift_flux_eq_increment]
  simp [haldaneEquatorPhaseLift]

end Coelestis.CondensedMatter
