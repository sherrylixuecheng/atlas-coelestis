import Coelestis.Electromagnetism.FraunhoferDiffraction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Uniformly illuminated circular aperture

A unit disk aperture satisfies the integrability and radius hypotheses. At zero spatial
frequency the Fraunhofer transform is the positive area of that disk; the disk is fed to
`fraunhofer_fourier_error_bound`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped FourierTransform

namespace Coelestis.Electromagnetism

private noncomputable def unitDiskAperture : AperturePlane → ℂ :=
  (Metric.ball (0 : AperturePlane) 1).indicator (fun _ ↦ 1)

private theorem disk_hyp : Integrable unitDiskAperture ∧
    (∀ᵐ r ∂volume, (1 : ℝ) < ‖r‖ → unitDiskAperture r = 0) := by
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr ?_, ?_⟩
  · exact integrableOn_const measure_ball_lt_top.ne
  · filter_upwards [] with r hr
    exact Set.indicator_of_notMem (by simpa using (not_lt_of_ge hr.le)) _

private theorem disk_fourier_zero : 𝓕 unitDiskAperture (0 : AperturePlane) = (Real.pi : ℂ) := by
  rw [Real.fourier_eq', unitDiskAperture]
  simp [integral_indicator_const, measurableSet_ball, Complex.real_smul, Measure.real,
    EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]

/-- Through the theorem: with curvature `a = 1` and radius `R = 1`, the chirped transform at zero
frequency lies within `∫ ‖aperture‖` of the known value `π`. -/
example : ‖𝓕 (fun r ↦ diffractionPhase (1 * ‖r‖ ^ 2) * unitDiskAperture r) (0 : AperturePlane) -
    (Real.pi : ℂ)‖ ≤ |(1 : ℝ)| * 1 ^ 2 * ∫ r, ‖unitDiskAperture r‖ := by
  rw [← disk_fourier_zero]
  exact fraunhofer_fourier_error_bound unitDiskAperture 1 1 zero_le_one disk_hyp.1 disk_hyp.2 0

end Coelestis.Electromagnetism
