import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic

/-!
# NP-04 · The integrated allowed beta rate for a massive electron

For total electron energy `E` between the rest energy `m` and the endpoint `E₀` (units `c = 1`),
the allowed spectrum without Coulomb distortion, recoil or neutrino mass is
`K √(E² − m²) E (E₀ − E)²`. For `m = 0` its integral is `K E₀⁵ / 30`. From
`E² − m² ≤ √(E² − m²) E ≤ E² − m²/2` the massive integral lies between two explicit polynomials,
and for `K > 0` and `0 < m ≤ E₀` it is strictly smaller than `K E₀⁵ / 30`.

Setting and assumptions: `0 ≤ m ≤ E₀` and a constant transition coefficient `K ≥ 0`. The spectrum
itself is an input. Not covered: the Fermi function, forbidden shape factors, recoil.

Proof sketch: compare integrands on `[m, E₀]` and integrate polynomials of degree four.

Catalogue id: NP-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- Integrated allowed rate for electron mass `m` and endpoint total energy `E₀`. -/
noncomputable def massiveBetaRate (K E₀ m : ℝ) : ℝ :=
  ∫ E in m..E₀, K * (Real.sqrt (E ^ 2 - m ^ 2) * E * (E₀ - E) ^ 2)

/-- Two-sided polynomial bounds for the massive allowed rate. -/
theorem massive_beta_rate_bounds {K E₀ m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hEnd : m ≤ E₀) :
    K * (E₀ ^ 5 / 30 - (E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5) -
        1 * m ^ 2 * (E₀ - m) ^ 3 / 3) ≤ massiveBetaRate K E₀ m ∧
      massiveBetaRate K E₀ m ≤
        K * (E₀ ^ 5 / 30 - (E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5) -
          1 / 2 * m ^ 2 * (E₀ - m) ^ 3 / 3) := by
  sorry

/-- A nonzero electron mass makes the integrated rate strictly smaller than `K E₀⁵ / 30`. -/
theorem massive_beta_rate_lt_sargent {K E₀ m : ℝ} (hK : 0 < K) (hm : 0 < m) (hEnd : m ≤ E₀) :
    massiveBetaRate K E₀ m < K * E₀ ^ 5 / 30 := by
  sorry

end Coelestis.NuclearPhysics
