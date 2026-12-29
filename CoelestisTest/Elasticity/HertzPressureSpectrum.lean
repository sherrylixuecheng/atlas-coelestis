import Coelestis.Elasticity.HertzPressureSpectrum

/-!
# EA-22 · Hertz spectrum checks

The transverse integral on the central unit chord is half of π, and the
actual unit-amplitude spectrum is absolutely integrable against inverse radius.
-/

set_option autoImplicit false

open Real MeasureTheory Coelestis.Elasticity ContinuumMechanics.Contact
open scoped FourierTransform

example : (∫ y : ℝ, hertzPressure 1 1 (0, y)) = π / 2 := by
  rw [hertz_pressure_chord_marginal 1 (a := 1) (by norm_num) 0]
  norm_num

example : Integrable (fun ξ : ℂ => ‖𝓕 (hertzPlanarSpectrumLoad 1 1) ξ‖ * ‖ξ‖⁻¹) :=
  hertz_pressure_fourier_weighted_integrable (by norm_num) (by norm_num)

open Filter in
open scoped Topology in
example (x : ℂ) :
    Tendsto (fun c : ℝ => boussinesqInwardSuperposition 1 1
      (hertzGaussianPressure c (fun y => hertzPressure 1 1 (y.re, y.im))) x 1) atTop
      (𝓝 (boussinesqInwardSuperposition 1 1 (fun y => hertzPressure 1 1 (y.re, y.im)) x 1)) :=
  (hertz_pressure_vector_superposition_limit (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 x (by norm_num : (0 : ℝ) ≤ 1)).2.2.1

open Filter in
open scoped Topology in
example :
    Tendsto (fun z : ℝ => (1 : ℂ) *
      (boussinesqLineDerivative 1 0
        (boussinesqTangentialSuperposition 1 1 (fun y => hertzPressure 1 1 (y.re, y.im)) 1) 0 z +
       boussinesqLineDerivative Complex.I 0
        (boussinesqTangentialSuperposition 1 1 (fun y => hertzPressure 1 1 (y.re, y.im)) Complex.I) 0 z) +
      (3 : ℂ) * boussinesqLineDerivative 0 1
        (boussinesqInwardSuperposition 1 1 (fun y => hertzPressure 1 1 (y.re, y.im))) 0 z)
      (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℂ)) := by
  simpa [hertzPressure, show (1 : ℂ) + 2 = 3 by norm_num] using (hertz_unregularized_traction_trace
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 + 1) 1 0).2
