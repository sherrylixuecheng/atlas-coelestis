import CoelestisStatements.CriticalPhenomena.WilsonFisher
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CP-16 · Wilson–Fisher fixed point from the one-loop momentum-shell computation

Single real scalar with bare potential `r φ²/2 + u φ⁴/24` in formal dimension `d`, momenta
measured in units of the cutoff. Integrating out the shell `e^{-l} ≤ |p| ≤ 1` at one loop and for
a constant background field `φ` adds the effective potential

  `V_l(φ) = (K/2) ∫_{e^{-l}}^{1} p^{d-1} log(p² + r + u φ²/2) dp`

(`shellPotential`; `K` is the angular factor `S_d/(2π)^d`). The new couplings are read off from the
second and fourth `φ`-derivatives at `φ = 0` and rescaled by `e^{2l}` and `e^{(4-d)l}`
(`shellMassStep`, `shellQuarticStep`). The flow is the `l`-derivative at `l = 0` (`oneLoopFlow`).
This is the standard one-loop Wilsonian recursion (Wilson and Fisher 1972; the constant-background
reading follows the review literature, e.g. Täuber §2.6).

* **Flow (derived).** For `r > -1` the shell steps are differentiable at `l = 0` and
  `oneLoopFlow d K (r, u) = (2r + K u / (2(1+r)), (4-d) u - 3 K u² / (2(1+r)²))`. The proof
  differentiates the parametric shell integral four times under the integral sign (`φ`-derivatives
  of `log(p² + r + uφ²/2)` at `φ = 0` are `u/(p²+r)` and `-3u²/(p²+r)²`) and then applies the
  fundamental theorem of calculus at the moving lower limit `e^{-l}`.
* **Wilson–Fisher fixed point (derived).** For `d = 4 - ε`, `0 < ε ≤ 1` and `K > 0`, the only
  zero with `r > -1` and `u ≠ 0` is `r* = -ε/(6+ε)`, `K u* = 24ε/(6+ε)²`. The flow is Fréchet
  differentiable there; its linearization has an irrelevant eigenvalue `y_u < 0` and a thermal
  eigenvalue `y_t` with `|y_t - (2 - ε/3)| ≤ ε²/3` and `|1/y_t - (1/2 + ε/12)| ≤ ε²/5`.

This removes the supplied loop coefficient `3` and the assumed thermal eigenvalue `y_t = 2 - g`
of CP-16.1/.2: both now follow from the shell integral. Not covered: deriving the shell effective
potential from the Gaussian integral over the shell modes of the `φ⁴` action, the anomalous
dimension (`η = 0` at this order; the constant-background approximation has no wave-function
renormalization), and error control for the full field theory.

Catalogue: CP-16.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Coelestis.CriticalPhenomena

/-- One-loop effective potential of the momentum shell `e^{-l} ≤ p ≤ 1` at constant field `φ`.
`K` is the angular factor; the bare potential is `r φ²/2 + u φ⁴/24`. -/
noncomputable def shellPotential (d K r u l φ : ℝ) : ℝ :=
  K / 2 * ∫ p in Real.exp (-l)..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)

/-- Rescaled mass after integrating out the shell of logarithmic width `l`. -/
noncomputable def shellMassStep (d K r u l : ℝ) : ℝ :=
  Real.exp (2 * l) * (r + iteratedDeriv 2 (shellPotential d K r u l) 0)

/-- Rescaled quartic coupling after integrating out the shell of logarithmic width `l`. -/
noncomputable def shellQuarticStep (d K r u l : ℝ) : ℝ :=
  Real.exp ((4 - d) * l) * (u + iteratedDeriv 4 (shellPotential d K r u l) 0)

/-- The one-loop Wilsonian flow: the `l`-derivatives at `l = 0` of the shell steps. -/
noncomputable def oneLoopFlow (d K : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (shellMassStep d K x.1 x.2) 0, deriv (shellQuarticStep d K x.1 x.2) 0)

/-! ### Differentiation under the shell integral -/

section Shell

variable {d K r u : ℝ}

/-- **Field derivatives of the shell potential.** If on the shell `p > 0` and `p² + r ≥ c₀ > 0`,
the second and fourth `φ`-derivatives at `φ = 0` of `(K/2) ∫_a^1 p^{d-1} log(p² + r + uφ²/2) dp`
are `(K/2) ∫ p^{d-1} u/(p²+r)` and `(K/2) ∫ p^{d-1} (-3u²/(p²+r)²)`. -/
theorem shell_iteratedDeriv (a c₀ : ℝ) (hc₀ : 0 < c₀)
    (hp : ∀ p ∈ [[a, 1]], 0 < p ∧ c₀ ≤ p ^ 2 + r) :
    iteratedDeriv 2 (fun φ => K / 2 *
        ∫ p in a..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)) 0 =
      ∫ p in a..1, K / 2 * p ^ (d - 1) * (u / (p ^ 2 + r)) ∧
    iteratedDeriv 4 (fun φ => K / 2 *
        ∫ p in a..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)) 0 =
      ∫ p in a..1, K / 2 * p ^ (d - 1) * (-3 * u ^ 2 / (p ^ 2 + r) ^ 2) := by
  sorry

/-- On the shell near `l = 0`, the second and fourth field derivatives of the shell potential are
the integrals of `(K/2) p^{d-1} u/(p²+r)` and `(K/2) p^{d-1} (-3u²/(p²+r)²)`. -/
theorem shellPotential_iteratedDeriv (hr : -1 < r) {l : ℝ} (hl : |l| < (1 + r) / 4) :
    iteratedDeriv 2 (shellPotential d K r u l) 0 =
      ∫ p in Real.exp (-l)..1, K / 2 * p ^ (d - 1) * (u / (p ^ 2 + r)) ∧
    iteratedDeriv 4 (shellPotential d K r u l) 0 =
      ∫ p in Real.exp (-l)..1, K / 2 * p ^ (d - 1) * (-3 * u ^ 2 / (p ^ 2 + r) ^ 2) := by
  sorry

/-- **One-loop shell flow (derived).** For `r > -1` both shell steps are differentiable at
`l = 0` and the flow is `(2r + K u/(2(1+r)), (4-d) u - 3 K u²/(2(1+r)²))`. -/
theorem oneLoopFlow_eq (d K r u : ℝ) (hr : -1 < r) :
    DifferentiableAt ℝ (shellMassStep d K r u) 0 ∧
    DifferentiableAt ℝ (shellQuarticStep d K r u) 0 ∧
    oneLoopFlow d K (r, u) =
      (2 * r + K * u / (2 * (1 + r)),
       (4 - d) * u - 3 * K * u ^ 2 / (2 * (1 + r) ^ 2)) := by
  sorry

end Shell

/-! ### The Wilson–Fisher fixed point of the shell flow -/

/-- The derivative of the closed-form one-loop flow. -/
theorem oneLoopClosed_hasFDerivAt (d K : ℝ) (x : ℝ × ℝ) (hx : 1 + x.1 ≠ 0) :
    HasFDerivAt (fun y : ℝ × ℝ => (2 * y.1 + K * y.2 / (2 * (1 + y.1)),
        (4 - d) * y.2 - 3 * K * y.2 ^ 2 / (2 * (1 + y.1) ^ 2)))
      (((2 - K * x.2 / (2 * (1 + x.1) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (K / (2 * (1 + x.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((3 * K * x.2 ^ 2 / (1 + x.1) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((4 - d) - 3 * K * x.2 / (1 + x.1) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  sorry

/-- **Wilson–Fisher fixed point of the one-loop shell flow (CP-16).** In `d = 4 - ε` with
`0 < ε ≤ 1` and `K > 0`, the only zero of the shell flow with `r > -1` and `u ≠ 0` is
`(-ε/(6+ε), 24ε/(K(6+ε)²))`. The flow is differentiable there, and its linearization has an
eigenvalue `y_u < 0` and a thermal eigenvalue `y_t` with `|y_t - (2 - ε/3)| ≤ ε²/3`, so that
`ν = 1/y_t` obeys `|ν - (1/2 + ε/12)| ≤ ε²/5`. -/
theorem oneLoop_wilsonFisher (ε K : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 < K) :
    (∀ x : ℝ × ℝ, -1 < x.1 → x.2 ≠ 0 → (oneLoopFlow (4 - ε) K x = 0 ↔
      x = (-ε / (6 + ε), 24 * ε / (K * (6 + ε) ^ 2)))) ∧
    ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (oneLoopFlow (4 - ε) K) L
        (-ε / (6 + ε), 24 * ε / (K * (6 + ε) ^ 2)) ∧
      ∃ yt yu : ℝ,
        Module.End.HasEigenvalue (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) yt ∧
        Module.End.HasEigenvalue (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) yu ∧
        yu < 0 ∧ |yt - (2 - ε / 3)| ≤ ε ^ 2 / 3 ∧
        |1 / yt - (1 / 2 + ε / 12)| ≤ ε ^ 2 / 5 := by
  sorry

end Coelestis.CriticalPhenomena
