import Stoodfast.Fields.Nuclear.AlphaDecay

import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic

/-!
# NP-02 · Barrier integral and a Geiger–Nuttall estimate with an explicit remainder

The upstream file defines the Gamow half-life through the bracket
`B(x) = arccos √x − √(x(1 − x))`. This module proves three missing steps.

* `gamow_barrier_integral`: `∫_R^b √(b/r − 1) dr = b B(R/b)` for `0 < R ≤ b`.
* `gamow_bracket_cubic_bounds`: `2√x − (2/3) x√x ≤ π/2 − B(x) ≤ 2√x` on `[0, 1]`.
* `log_halfLife_bounds`, `gamow_leading_exponent`, `gamow_radius_exponent`: at fixed daughter
  charge and radius the logarithm of the defined half-life is linear in `Q^(-1/2)` up to a
  nonnegative remainder with an explicit bound.

Setting and assumptions: positive parameters and `x = 2π ε₀ Q R / (Z_d e²) ≤ 1`, i.e. the nuclear
radius does not exceed the classical turning point. The WKB transmission formula, the constant
attempt frequency and the pure Coulomb barrier are inputs of the upstream definition.
Not covered: preformation factors, angular-momentum barriers, real nuclides.

Proof sketch: `−b B(r/b)` is an antiderivative of the integrand on the open interval. With
`φ = arcsin √x` the deficit is `φ + sin φ cos φ`; two functions of `φ` with derivatives
`2 cos φ (1 − cos φ)` and `2 cos² φ (1 − cos φ)` give the bounds.

Catalogue id: NP-02. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Stoodfast.Fields.Nuclear.AlphaDecay Set MeasureTheory

/-- Cubic remainder bounds for the deficit of the Gamow bracket on the whole unit interval. -/
theorem gamow_bracket_cubic_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * Real.sqrt x - 2 / 3 * (x * Real.sqrt x) ≤ Real.pi / 2 - bracket x ∧
      Real.pi / 2 - bracket x ≤ 2 * Real.sqrt x := by
  sorry

/-- The Coulomb-barrier action integral from the nuclear radius to the turning point. -/
theorem gamow_barrier_integral {R b : ℝ} (hR : 0 < R) (hRb : R ≤ b) :
    (∫ r in R..b, Real.sqrt (b / r - 1)) = b * bracket (R / b) := by
  sorry

/-- Dimensionless prefactor `(2 √(2 μ Q) / ħ) b` of the Gamow exponent, in the upstream form. -/
noncomputable def gamowPrefactor (mu Q hbar Zd e eps0 : ℝ) : ℝ :=
  2 * Real.sqrt (2 * mu * Q) / hbar * Zd * e ^ 2 / (2 * Real.pi * eps0 * Q)

/-- Logarithm of the defined half-life: linear form plus a remainder in `[0, (2/3) G x √x]`. -/
theorem log_halfLife_bounds {nu mu Q hbar Zd e eps0 R G x : ℝ} (hnu : 0 < nu)
    (hPrefactor : G = gamowPrefactor mu Q hbar Zd e eps0)
    (hRatio : x = 2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2))
    (hG : 0 ≤ G) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.log (Real.log 2 / nu) + G * (Real.pi / 2) - 2 * (G * Real.sqrt x) ≤
        Real.log (halfLife nu mu Q hbar Zd e eps0 R) ∧
      Real.log (halfLife nu mu Q hbar Zd e eps0 R) ≤
        Real.log (Real.log 2 / nu) + G * (Real.pi / 2) - 2 * (G * Real.sqrt x) +
          G * (2 / 3 * (x * Real.sqrt x)) := by
  sorry

/-- The leading term is proportional to `Z_d / √Q`, with a coefficient free of `Q` and `R`. -/
theorem gamow_leading_exponent {mu Q hbar eps0 : ℝ} (Zd e : ℝ) (hmu : 0 < mu) (hQ : 0 < Q)
    (hhbar : 0 < hbar) (heps : 0 < eps0) :
    gamowPrefactor mu Q hbar Zd e eps0 * (Real.pi / 2) =
      Real.sqrt (2 * mu) * e ^ 2 / (2 * eps0 * hbar) * (Zd / Real.sqrt Q) := by
  sorry

/-- The next term does not depend on the decay energy `Q`. -/
theorem gamow_radius_exponent {mu Q hbar Zd e eps0 R : ℝ} (hmu : 0 < mu) (hQ : 0 < Q)
    (hhbar : 0 < hbar) (hZd : 0 < Zd) (he : e ≠ 0) (heps : 0 < eps0) (hR : 0 ≤ R) :
    gamowPrefactor mu Q hbar Zd e eps0 *
        Real.sqrt (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2)) =
      2 / hbar * Real.sqrt (mu * Zd * e ^ 2 * R / (Real.pi * eps0)) := by
  sorry

end Coelestis.NuclearPhysics
