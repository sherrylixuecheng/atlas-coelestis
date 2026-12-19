import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Hard-sphere compressibility from the core moment (PS-21)

At unit hard-sphere diameter the Wertheim–Thiele core polynomial is supported
on the unit core. We integrate it with the spherical Jacobian and use the
zero-wavevector Ornstein–Zernike relation to give the inverse compressibility.
This calculation takes the core polynomial as input; solving the closure for
the polynomial is a separate step.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Direct correlation on the interior of the unit core. The exterior value is zero. -/
noncomputable def percusYevickCore (η r : ℝ) : ℝ :=
  -(1 + 2 * η)^2 / (1 - η)^4 +
    (6 * η * (1 + η / 2)^2 / (1 - η)^4) * r -
    (η * (1 + 2 * η)^2 / (2 * (1 - η)^4)) * r^3

/-- At diameter one, the radial Jacobian times the number density is `24η r²`. -/
theorem percusYevick_inverse_compressibility (η : ℝ) (hPacking : η < 1) :
    1 - 24 * η * (∫ r in (0 : ℝ)..1, r^2 * percusYevickCore η r) =
      (1 + 2 * η)^2 / (1 - η)^4 := by
  let a := -(1 + 2 * η)^2 / (1 - η)^4
  let b := 6 * η * (1 + η / 2)^2 / (1 - η)^4
  let c := η * (1 + 2 * η)^2 / (2 * (1 - η)^4)
  have ha : IntervalIntegrable (fun r : ℝ => a * r^2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun r : ℝ => a * r^2)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun r : ℝ => b * r^3) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun r : ℝ => b * r^3)).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun r : ℝ => c * r^5) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun r : ℝ => c * r^5)).intervalIntegrable _ _
  simp_rw [show ∀ r : ℝ, r^2 * percusYevickCore η r = a * r^2 + b * r^3 - c * r^5 by
    intro r
    change r^2 * (a + b * r - c * r^3) = _
    ring]
  rw [intervalIntegral.integral_sub (ha.add hb) hc, intervalIntegral.integral_add ha hb]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  dsimp [a, b, c]
  field_simp [sub_ne_zero.mpr hPacking.ne']
  ring

end Coelestis.SoftMatter
