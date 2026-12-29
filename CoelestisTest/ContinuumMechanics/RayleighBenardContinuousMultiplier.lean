import Coelestis.ContinuumMechanics.RayleighBenardContinuousMultiplier

/-! Fundamental frequency checks for the complex spectral multiplier. -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

namespace Coelestis.ContinuumMechanics

example : rayleighContinuousA (0, 0) = Real.pi ^ 2 := by
  simp [rayleighContinuousA]

example : rayleighContinuousS (0, 0) = 0 :=
  rayleigh_continuous_s_zero 0

example : (rayleighContinuousMultiplier 1 0 1 (0, 0) (0, 1)).2 =
    Complex.ofReal (Real.exp (-(Real.pi ^ 2))) := by
  simp [rayleighContinuousMultiplier, rayleighContinuousA]

example : rayleighContinuousMultiplier 1 0 0 (0, 0) (![1, Complex.I], 1) =
    (![1, Complex.I], 1) :=
  rayleigh_continuous_multiplier_zero 1 0 (0, 0) (![1, Complex.I], 1)

private noncomputable def transverseDatum : RayleighHorizontalFrequency → ℂ :=
  (Metric.ball 0 1).indicator (fun _ => 1)

example : transverseDatum 0 = 1 := by
  classical
  simp [transverseDatum]

example :
    ∃ U : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency),
      Continuous U ∧ U 0 =ᵐ[volume] transverseDatum := by
  have hLp : MemLp transverseDatum 2 volume :=
    memLp_indicator_const _ Metric.isOpen_ball.measurableSet.nullMeasurableSet _
      (Or.inr measure_ball_lt_top.ne)
  obtain ⟨U, hcont, hU⟩ :=
    rayleigh_continuous_transverse_zero_evolution 1 (by norm_num) transverseDatum hLp
  exact ⟨U, hcont, by simpa [rayleighContinuousTransverseZero] using hU 0⟩

end Coelestis.ContinuumMechanics
