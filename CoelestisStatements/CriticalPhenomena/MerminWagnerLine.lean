import Mathlib

/-!
# CP-11 · One-dimensional infrared estimate

In units of unit stiffness, a field mass h cuts off a momentum integral
whose integrand is at least 1/(2h) on the interval from zero to √h.
This gives a quantitative order-parameter bound with a fourth-root
field scale whenever the one-dimensional thermodynamic infrared
inequality holds. Deriving that inequality from the spin Hamiltonian
requires the finite-volume Bogoliubov argument and limit.
-/

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- One-sided momentum integral for the one-dimensional infrared estimate. -/
noncomputable def merminWagnerLineIntegral (R h : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, (r ^ 2 + h)⁻¹

/-- Restricting the integral to the interval up to the square-root scale
exhibits divergence of order at least the inverse square root. -/
theorem merminWagner_line_integral_lower (R h : ℝ) (hh : 0 < h)
    (hR : Real.sqrt h ≤ R) :
    1 / (2 * Real.sqrt h) ≤ merminWagnerLineIntegral R h := by
  sorry

/-- Quantitative suppression in the one-dimensional thermodynamic
infrared inequality at positive field. -/
theorem merminWagner_line_order_bound (m R h K : ℝ) (hh : 0 < h)
    (hR : Real.sqrt h ≤ R) (hbound : m ^ 2 * merminWagnerLineIntegral R h ≤ K) :
    m ^ 2 ≤ 2 * K * Real.sqrt h := by
  sorry

end Coelestis.CriticalPhenomena
