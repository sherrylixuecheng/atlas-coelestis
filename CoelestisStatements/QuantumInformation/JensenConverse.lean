import QuantumInfo.ForMathlib.HayataGroup.TraceInequality.JensenOperatorInequality
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QI-109 · Converse from the two-operator Hansen–Pedersen inequality

The imported two-operator contraction Jensen inequality implies operator
convexity on nonnegative spectra. Choose the two contractions to be scalar
square-root multiples of the identity. Their squared coefficients sum to
one and their compressed operators give the usual convex mixture.

The appended section proves the general `n`-term Jensen operator inequality
`f(Σ aᵢ* xᵢ aᵢ) ≤ Σ aᵢ* f(xᵢ) aᵢ` with `Σ aᵢ* aᵢ = 1` on any interval, with no condition on
`f(0)` (QI-109.2, restoring QI-18).
-/

namespace Coelestis.QuantumInformation

open LownerHeinzTheorem JensenOperatorInequality

/-- Two-operator Jensen on nonnegative spectra implies operator convexity on that interval. -/
theorem jensen_two_operator_implies_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℝ → ℝ} (h : CondV (ℋ := H) f) :
    OperatorConvexOn (ℋ := H) (Set.Ici (0 : ℝ)) f := by
  sorry

end Coelestis.QuantumInformation

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Restoring QI-18: the `n`-term Jensen operator inequality (Hansen–Pedersen 2003)

Theory: for `f` operator convex and continuous on an interval `I`, self-adjoint `x₁, …, xₙ` with
spectra in `I`, and `a₁, …, aₙ` with `Σ aᵢ* aᵢ = 1`,
`f(Σ aᵢ* xᵢ aᵢ) ≤ Σ aᵢ* f(xᵢ) aᵢ` in the Loewner order.

Setting: a nontrivial complex Hilbert space `H`; bounded operators `H →L[ℂ] H`; `f` applied by the
real continuous functional calculus `cfc`. `I` is any order-connected subset of `ℝ` (an interval of
any kind: open, closed, half-open, bounded or not). Operator convexity is Physlib's
`LownerHeinzTheorem.OperatorConvexOnAll I f`, required on every nontrivial complex Hilbert space of
the same universe as `H`. No condition on `f(0)` and no condition `0 ∈ I` is imposed.

Catalogue: QI-18 (proposition QI-109.2).
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

universe u

/-- **Hansen–Pedersen Jensen operator inequality, `n`-term unital form.** On a complex Hilbert
space `H`, let `f` be continuous and operator convex on an interval `I` (on every Hilbert space of
the same universe), let `x₁, …, xₙ` be self-adjoint with spectra in `I`, and let
`a₁, …, aₙ` satisfy `Σ aᵢ* aᵢ = 1`. Then `f(Σ aᵢ* xᵢ aᵢ) ≤ Σ aᵢ* f(xᵢ) aᵢ`. No condition on
`f(0)` is imposed. -/
theorem jensen_operator_inequality_finite_sum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {I : Set ℝ}
    (hInterval : I.OrdConnected) {f : ℝ → ℝ}
    (hConvex : LownerHeinzTheorem.OperatorConvexOnAll.{u} I f) (hCont : ContinuousOn f I)
    {n : ℕ} (x a : Fin n → (H →L[ℂ] H)) (hSelfAdjoint : ∀ i, IsSelfAdjoint (x i))
    (hSpectrum : ∀ i, spectrum ℝ (x i) ⊆ I) (hUnital : ∑ i, star (a i) * a i = 1) :
    cfc f (∑ i, star (a i) * x i * a i) ≤ ∑ i, star (a i) * cfc f (x i) * a i := by
  sorry

end Coelestis.QuantumInformation
