import CoelestisStatements.QuantumFieldTheory.ScalarBubbleCut

/-!
# QF-32 · Euclidean parameter and radial reduction of the subtracted bubble

Positive Euclidean denominators combine by a Feynman-parameter integral.
The shifted radial loop integral is then evaluated with its zero-momentum
subtraction already in the integrand. For spacelike momentum this yields
the logarithm of the same invariant denominator used by the regulated
cut. The Lorentzian Wick rotation and analytic continuation of the
four-dimensional loop are separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Combining two positive propagators is valid even for equal denominators.
The primitive uses x divided by the interpolating denominator. -/
theorem scalar_bubble_combine_propagators (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in 0..1, 1 / (x * a + (1 - x) * b) ^ 2) = 1 / (a * b) := by
  sorry

private noncomputable def scalarBubbleRadialPrimitive (a b u : ℝ) : ℝ :=
  Real.log ((u + a) / (u + b)) + a / (u + a) - b / (u + b)

/-- The subtracted Euclidean radial integral is absolutely integrable and
equals the log of the reference denominator divided by the shifted one. -/
theorem scalar_bubble_subtracted_radial (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u / (u + a) ^ 2 - u / (u + b) ^ 2) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), (u / (u + a) ^ 2 - u / (u + b) ^ 2)) = Real.log (b / a) := by
  sorry

/-- At spacelike invariant momentum, parameter averaging the shifted radial
bubble with its zero-momentum subtraction gives the normalized log kernel. -/
theorem scalar_bubble_spacelike_log (m s : ℝ) (hm : 0 < m) (hs : s ≤ 0) :
    (∫ x in Icc (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
      (u / (u + scalarBubbleDenominator m s x) ^ 2 - u / (u + m ^ 2) ^ 2)) =
    ∫ x in Icc (0 : ℝ) 1, Real.log (m ^ 2 / scalarBubbleDenominator m s x) := by
  sorry

end Coelestis.QuantumFieldTheory
