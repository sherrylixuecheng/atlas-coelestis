import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# QA-19 · One-dimensional Weyl lemma for `u'' = Q u` (statement)

**Theory.** A locally integrable distributional solution of `u'' = Q u` on an open interval,
with `Q` continuous, equals almost everywhere a classical `C²` solution.

**Setting.** `U ⊆ ℝ` open and order-connected (open intervals, open rays, `ℝ`); `Q : ℝ → ℂ`
continuous on `U`; `u : ℝ → ℂ` locally integrable on `U`.

**Assumptions.** "Distributional solution" is stated by test functions:
`∫ u φ'' = ∫ φ Q u` for every real `C^∞` function `φ` with compact support contained in `U`
(`hweak`).

**Conclusion.** There is `v`, `C²` on `U`, with `v'' = Q v` at every point of `U` and `u = v`
almost everywhere on `U`.

**Not covered.** Higher dimensions, first-order terms, discontinuous `Q`.

Catalogue: QA-19.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Coelestis.AdvancedQuantum

/-- **One-dimensional Weyl lemma for `u'' = Q u`.** -/
theorem weyl_second_order_ode {U : Set ℝ} (hU : IsOpen U) (hconn : U.OrdConnected)
    {Q u : ℝ → ℂ} (hQ : ContinuousOn Q U) (hu : LocallyIntegrableOn u U)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * u x = ∫ x, (φ x : ℂ) * (Q x * u x)) :
    ∃ v : ℝ → ℂ, ContDiffOn ℝ 2 v U ∧ (∀ x ∈ U, deriv (deriv v) x = Q x * v x) ∧
      ∀ᵐ x, x ∈ U → u x = v x := by
  sorry

end Coelestis.AdvancedQuantum
