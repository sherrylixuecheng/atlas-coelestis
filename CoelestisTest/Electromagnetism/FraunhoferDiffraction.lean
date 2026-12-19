import Coelestis.Electromagnetism.FraunhoferDiffraction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Uniformly illuminated circular aperture

A unit disk aperture satisfies the integrability and radius hypotheses. At zero spatial
frequency the Fraunhofer transform is the positive area of that disk.
-/

set_option autoImplicit false

open MeasureTheory
open scoped FourierTransform

namespace Coelestis.Electromagnetism

private noncomputable def unitDiskAperture : AperturePlane → ℂ :=
  (Metric.ball (0 : AperturePlane) 1).indicator (fun _ ↦ 1)

example : Integrable unitDiskAperture ∧
    (∀ᵐ r ∂volume, (1 : ℝ) < ‖r‖ → unitDiskAperture r = 0) := by
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr ?_, ?_⟩
  · exact integrableOn_const measure_ball_lt_top.ne
  · filter_upwards [] with r hr
    exact Set.indicator_of_notMem (by simpa using (not_lt_of_ge hr.le)) _

example : 𝓕 unitDiskAperture (0 : AperturePlane) = (Real.pi : ℂ) := by
  rw [Real.fourier_eq', unitDiskAperture]
  simp [integral_indicator_const, measurableSet_ball, Complex.real_smul, Measure.real,
    EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]

end Coelestis.Electromagnetism
