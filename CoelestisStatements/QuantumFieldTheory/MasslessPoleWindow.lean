import Mathlib

/-!
# QF-243 · A finite-momentum window bound for the massless pole

Use the `MasslessPoleWeight` convention: the spectral variable `s` is mass
squared, the Euclidean variable `q` is positive momentum squared, and the
rescaled propagator is `q ∫ (q + s)⁻¹ dμ`. Isolating the zero atom leaves the
positive spectrum. Its contribution on the window `(0, a)` can be bounded
above by the window weight and below by that weight times `q / (q + a)`.
The tail `[a, ∞)` contributes at most its weight times the same factor.
A gap below `a` therefore gives an explicit bound linear in `q`. The
spectral measure is supplied, positive and finite.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace Coelestis.QuantumFieldTheory

/-- Two-sided finite-momentum bounds on the excess above the massless atom,
in terms of the positive low-mass window and the remaining spectral weight. -/
theorem massless_pole_window_error (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (q : ℝ) (hq : 0 < q) (a : ℝ≥0) (ha : 0 < a) :
    let error := q * (∫ s : ℝ≥0, (q + (s : ℝ))⁻¹ ∂μ) - μ.real {0}
    (q / (q + (a : ℝ))) * μ.real (Ioo 0 a) ≤ error ∧
      error ≤ μ.real (Ioo 0 a) + (q / (q + (a : ℝ))) * μ.real (Ici a) := by
  sorry

/-- A mass-square gap leaves only the tail contribution, with an explicit
rational bound and a bound linear in Euclidean momentum squared. -/
theorem massless_pole_error_of_gap (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (q : ℝ) (hq : 0 < q) (a : ℝ≥0) (ha : 0 < a) (hGap : μ (Ioo 0 a) = 0) :
    let error := q * (∫ s : ℝ≥0, (q + (s : ℝ))⁻¹ ∂μ) - μ.real {0}
    0 ≤ error ∧ error ≤ (q / (q + (a : ℝ))) * μ.real (Ici a) ∧
      error ≤ (q / (a : ℝ)) * μ.real (Ici a) := by
  sorry

end Coelestis.QuantumFieldTheory
