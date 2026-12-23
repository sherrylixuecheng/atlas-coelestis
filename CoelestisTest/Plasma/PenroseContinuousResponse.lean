import Coelestis.Plasma.PenroseContinuousResponse

/-! # Tests for PL-13 (`PenroseContinuousResponse`)

The zero derivative quotient gives zero response at all phase speeds. For the
Gaussian quotient `g v = exp (-v²)` the zero-speed response is `√π`, and since
`1 < √π` the root theorem applies with wavenumber `k = 1`. -/
set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory

example (s : ℝ) : penroseImaginaryResponse (fun _ => 0) s = 0 := by
  simp [penroseImaginaryResponse]

/-- Known answer: the Gaussian quotient has zero-speed response `√π`. -/
example : penroseImaginaryResponse (fun v => Real.exp (-1 * v ^ 2)) 0 = Real.sqrt Real.pi := by
  rw [(penrose_imaginary_response_limits _ (integrable_exp_neg_mul_sq one_pos)).2.1,
    integral_gaussian, div_one]

/-- Witness: an integrable quotient with threshold `√π > 1 = k²` has a growing-axis root. -/
example : ∃ s : ℝ, 0 < s ∧ penroseImaginaryResponse (fun v => Real.exp (-1 * v ^ 2)) s = 1 ^ 2 :=
  penrose_continuous_imaginary_root _ (integrable_exp_neg_mul_sq one_pos) 1 one_pos (by
    rw [integral_gaussian, div_one, one_pow]
    exact (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; linarith [Real.pi_gt_three]))

end Coelestis.Plasma
