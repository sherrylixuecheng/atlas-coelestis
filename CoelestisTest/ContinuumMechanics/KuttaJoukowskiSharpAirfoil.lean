import Coelestis.ContinuumMechanics.KuttaJoukowskiSharpAirfoil

/-! A cambered finite-thickness body and a symmetric nonzero-incidence lift check. -/

set_option autoImplicit false

open Complex Filter
open scoped Topology ComplexConjugate

namespace Coelestis.ContinuumMechanics

private noncomputable def camberedCenter : ℂ := -1 + I

private theorem cambered_center_re : camberedCenter.re < 0 := by
  norm_num [camberedCenter, Complex.add_re, Complex.neg_re]

private theorem cambered_circulation :
    sharpAirfoilKuttaCirculation 1 camberedCenter 1 = -4 * Real.pi := by
  norm_num [sharpAirfoilKuttaCirculation, camberedCenter, Complex.sub_im,
    Complex.add_im, Complex.neg_im]
  <;> ring

/-- Camber produces circulation and upward force at zero incidence. The conjugate
velocity stays finite and nonzero at the trailing edge. -/
example :
    sharpAirfoilKuttaCirculation 1 camberedCenter 1 = -4 * Real.pi ∧
    Tendsto (sharpAirfoilQuotientVelocity 1 camberedCenter 1 (-4 * Real.pi))
      (𝓝[sharpAirfoilExterior 1 camberedCenter] (1 : ℂ))
      (𝓝 ((6 / 25 : ℂ) + (8 / 25 : ℂ) * I)) ∧
    sharpAirfoilForce 1 camberedCenter 1 1 0 = (4 * Real.pi : ℝ) * I := by
  refine ⟨cambered_circulation, ?_, ?_⟩
  · have h := (sharp_airfoil_kutta_selection 1 camberedCenter 1 (by norm_num) cambered_center_re).2.2
    rw [cambered_circulation] at h
    convert h using 2
    apply Complex.ext <;>
      norm_num [camberedCenter, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two]
  · rw [(sharp_airfoil_pressure_force 1 camberedCenter 1 1 0 (by norm_num) cambered_center_re).2,
      cambered_circulation]
    simp
    push_cast
    ring

/-- The symmetric finite-thickness example has lift 4π at incidence π/6. -/
example :
    ((sharpAirfoilForce 1 (-1) (sharpAirfoilIncidence 1 (Real.pi / 6)) 1 0) *
      sharpAirfoilIncidence 1 (Real.pi / 6)).im = 4 * Real.pi := by
  have h := (sharp_airfoil_symmetric_lift 1 1 1 (Real.pi / 6) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  norm_num [Real.sin_pi_div_six, Complex.mul_im] at h ⊢
  linarith

end Coelestis.ContinuumMechanics
