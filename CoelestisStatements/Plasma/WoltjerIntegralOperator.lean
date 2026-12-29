import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PL-12 · A Schur bound for a vector integral operator

A strongly measurable linear kernel dominated by a nonnegative scalar
function with uniformly bounded row and column integrals acts on real
vector-valued (L^2). Weighted Cauchy–Schwarz followed by Tonelli bounds
the operator by the common row and column bound. The resulting operator
agrees almost everywhere with the Bochner integral, whose row integrands
are integrable almost everywhere.

Reference: Cantarella, DeTurck and Gluck, J. Math. Phys. 42, 876–905 (2001),
§VII, doi:10.1063/1.1329659. Catalogue parent: PL-12.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace Coelestis.Plasma

/-- The vector-valued Schur bound with the same row and column constants. -/
theorem woltjer_schur_integral_operator {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → E →L[ℝ] E) (hK : StronglyMeasurable K)
    (w : X × X → ℝ≥0∞) (hw : Measurable w) (M : ℝ≥0)
    (hBound : ∀ p v, ‖K p v‖ₑ ≤ w p * ‖v‖ₑ)
    (hRow : ∀ᵐ x ∂μ, (∫⁻ y, w (x, y) ∂μ) ≤ M)
    (hCol : ∀ᵐ y ∂μ, (∫⁻ x, w (x, y) ∂μ) ≤ M) :
    ∃ T : Lp E 2 μ →L[ℝ] Lp E 2 μ, ‖T‖ ≤ (M : ℝ) ∧
      ∀ f : Lp E 2 μ,
        (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) μ) ∧
        (T f : X → E) =ᵐ[μ] fun x => ∫ y, K (x, y) (f y) ∂μ := by
  sorry

end Coelestis.Plasma
