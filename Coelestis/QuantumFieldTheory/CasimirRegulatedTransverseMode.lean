import Mathlib

/-!
# QF-26 · Regulated transverse energy of a separated plate mode

The radial transverse-momentum integral at one normal mode can be
expressed in the frequency coordinate, where its density is ω².
The exponential regulator gives an explicit primitive and cutoff
formula in that coordinate. This leaves mode quantization,
the sum/integral subtraction, and the perfect-conductor limit open.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The energy integral in the radial frequency coordinate, with finite cutoff. -/
theorem casimir_regulated_frequency_integral (τ a b : ℝ) (hτ : τ ≠ 0) :
    (∫ x in a..b, x^2 * Real.exp (-τ * x)) =
      Real.exp (-τ * a) * (a^2 / τ + 2 * a / τ^2 + 2 / τ^3) -
      Real.exp (-τ * b) * (b^2 / τ + 2 * b / τ^2 + 2 / τ^3) := by
  let p (x : ℝ) := x^2 / τ + 2 * x / τ^2 + 2 / τ^3
  let F (x : ℝ) := -(Real.exp (-τ * x) * p x)
  have hp (x : ℝ) : HasDerivAt p (2 * x / τ + 2 / τ^2) x := by
    have h := (((hasDerivAt_id x).pow 2).div_const τ).add
      (((hasDerivAt_id x).const_mul 2).div_const (τ^2))
    simpa [p, id, pow_one] using h.add_const (2 / τ^3)
  have hF (x : ℝ) : HasDerivAt F (x^2 * Real.exp (-τ * x)) x := by
    have h := ((((hasDerivAt_id x).const_mul (-τ)).exp).mul (hp x)).neg
    refine h.congr_deriv ?_
    dsimp [id, p]
    field_simp [hτ] <;> ring
  have hc : Continuous (fun x => x^2 * Real.exp (-τ * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hc.intervalIntegrable _ _)]
  dsimp [F, p]
  ring

end Coelestis.QuantumFieldTheory
