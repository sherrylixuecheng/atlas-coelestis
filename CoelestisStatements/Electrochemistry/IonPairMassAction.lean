import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# EC-13 · Bjerrum integral substitution and ion-pair mass action

**Theory.** The two forms of the Bjerrum integral agree under `r = L/y`. For a 1:1 electrolyte
of analytical concentration `c` with association constant `K`, the free fraction `α` solves
`1 - α = K c α²` when activity coefficients are one. With the Debye–Hückel limiting law
`log γ± = -A √(α c)` the free concentration `x = t²` (units with `A = 1`) solves
`K t⁴ exp(-2 t) + t² = c`.

**Results.** The substitution; the unique ideal free fraction, in closed form; an example with
three free concentrations when the limiting law is used (`K = 100`, `c = 30`), so uniqueness does
not survive that activity correction without a bound on `K`.

**Proof sketch.** Change of variables in the interval integral; algebra of the positive root;
intermediate value theorem at `t = 0, 2, 4, 6` with `2.718 < e < 2.719`.

**Not covered.** Validity of the limiting law at these concentrations. The accompanying note
proves the sharp threshold `K ≤ 43.10…` for uniqueness at every `c`; it is not in this file.
Catalogue id: EC-13 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Set

/-- The radial Boltzmann form and the dimensionless form of the Bjerrum integral agree. -/
theorem bjerrum_integral_substitution {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    ∫ r in a..L / 2, r ^ 2 * Real.exp (L / r) =
      L ^ 3 * ∫ y in (2 : ℝ)..L / a, Real.exp y / y ^ 4 := by
  sorry

/-- Ideal mass action has exactly one free fraction in `(0, 1)`. -/
theorem ionPair_freeFraction_unique {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃! α : ℝ, 0 < α ∧ α < 1 ∧ 1 - α = K * c * α ^ 2 := by
  sorry

/-- With Debye–Hückel limiting-law activities the mass-action equation can have three free
concentrations `x = t²` below the analytical concentration `30`. -/
theorem ionPair_limitingLaw_three_solutions :
    ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ ^ 2 < 30 ∧
      100 * t₁ ^ 4 * Real.exp (-2 * t₁) + t₁ ^ 2 = 30 ∧
      100 * t₂ ^ 4 * Real.exp (-2 * t₂) + t₂ ^ 2 = 30 ∧
      100 * t₃ ^ 4 * Real.exp (-2 * t₃) + t₃ ^ 2 = 30 := by
  sorry

end Coelestis.Electrochemistry
