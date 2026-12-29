import CoelestisStatements.Plasma.WoltjerIntegralOperator
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# PL-12 · Compactness of a continuous integral kernel

On a finite measure supported almost everywhere on a compact set, a
continuous kernel on the square of the set is uniformly approximated
by interpolating finitely many of its output rows. The approximating
operators have finite-dimensional ranges and the uniform errors
control their operator norms by the Schur bound.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Coelestis.Plasma

/-- A continuous integral realization on a compactly supported finite measure
is compact on vector-valued (L^2) when the value space is finite-dimensional. -/
theorem woltjer_continuous_integral_operator_compact {X E : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : IsCompact S)
    (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    (K : X × X → E →L[ℝ] E) (hK : Continuous K)
    (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hRealizes : ∀ f : Lp E 2 μ, (T f : X → E) =ᵐ[μ]
      fun x => ∫ y, K (x, y) (f y) ∂μ) :
    IsCompactOperator T := by
  sorry

/-- A continuous reciprocal kernel on a compactly supported finite measure
gives a symmetric (L^2) realization. -/
theorem woltjer_continuous_integral_operator_symmetric {X E : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : IsCompact S)
    (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    (K : X × X → E →L[ℝ] E) (hK : Continuous K)
    (hRecip : ∀ x y u v, ⟪K (x, y) u, v⟫ = ⟪u, K (y, x) v⟫)
    (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hRealizes : ∀ f : Lp E 2 μ, (T f : X → E) =ᵐ[μ]
      fun x => ∫ y, K (x, y) (f y) ∂μ) :
    ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫ := by
  sorry

end Coelestis.Plasma
