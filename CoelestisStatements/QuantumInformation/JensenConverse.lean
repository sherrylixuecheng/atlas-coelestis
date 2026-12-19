import QuantumInfo.ForMathlib.HayataGroup.TraceInequality.JensenOperatorInequality
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QI-109 · Converse from the two-operator Hansen–Pedersen inequality

The imported two-operator contraction Jensen inequality implies operator
convexity on nonnegative spectra. Choose the two contractions to be scalar
square-root multiples of the identity. Their squared coefficients sum to
one and their compressed operators give the usual convex mixture.
-/

namespace Coelestis.QuantumInformation

open LownerHeinzTheorem JensenOperatorInequality

/-- Two-operator Jensen on nonnegative spectra implies operator convexity on that interval. -/
theorem jensen_two_operator_implies_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℝ → ℝ} (h : CondV (ℋ := H) f) :
    OperatorConvexOn (ℋ := H) (Set.Ici (0 : ℝ)) f := by
  sorry

end Coelestis.QuantumInformation
