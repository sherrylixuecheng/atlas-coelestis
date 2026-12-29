import CoelestisStatements.Plasma.GradShafranovAxisExtension
import CoelestisStatements.Plasma.GradShafranovCriticalLimit

/-!
# The normalized Grad–Shafranov residual at the geometric axis (PL-11)

Use the squared-radius flux `ψ(R,Z) = ψ₀ + R² u(R²,Z)` and toroidal profile
`F(a) = (a - ψ₀) g(a)`. For C² `u` and C¹ `g` and pressure profile `p`,
the usual scalar residual at positive radius factors as `R² H(R²,Z)`.
The chain rule computes the radial and axial second derivatives. Cancelling
the radial denominator then yields an expression for `H` that is
continuous at squared radius zero. Its value there is the right radial
limit of the scalar residual divided by `R²`.

The permeability parameter is arbitrary for these scalar identities.
The profiles are prescribed. The results give the axis condition as a
limit of the scalar equation, without a pointwise force-balance hypothesis.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- Regular expression for the scalar residual divided by `R²`, with
coordinates `q = (R², Z)`. -/
noncomputable def gsNormalizedAxisResidual (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ)
    (g p : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let χ := ψ₀ + q.1 * u q
  8 * fluxDerivR u q + 4 * q.1 * fluxDerivR (fluxDerivR u) q +
    fluxDerivZ (fluxDerivZ u) q +
    u q * g χ * (g χ + q.1 * u q * deriv g χ) + μ * deriv p χ

/-- At positive radius, the classical residual is `R²` times the regular expression. -/
theorem gradShafranov_residual_eq_radius_sq_mul_normalized
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : Differentiable ℝ g) (R Z : ℝ) (hR : 0 < R) :
    gradShafranovResidual (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) p μ (R, Z) =
      R ^ 2 * gsNormalizedAxisResidual ψ₀ μ u g p (R ^ 2, Z) := by
  sorry

/-- The regular expression is continuous in the squared-radius and axial coordinates. -/
theorem gradShafranov_normalized_axis_residual_continuous
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) :
    Continuous (gsNormalizedAxisResidual ψ₀ μ u g p) := by
  sorry

/-- The regular expression on the axis involves the first squared-radius
derivative and the second axial derivative of `u`. -/
theorem gradShafranov_normalized_axis_residual_at_zero
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ) (Z : ℝ) :
    gsNormalizedAxisResidual ψ₀ μ u g p (0, Z) =
      8 * fluxDerivR u (0, Z) + fluxDerivZ (fluxDerivZ u) (0, Z) +
        u (0, Z) * (g ψ₀) ^ 2 + μ * deriv p ψ₀ := by
  sorry

/-- The positive-radius quotient has a finite right limit at the geometric axis. -/
theorem gradShafranov_normalized_residual_tendsto_axis
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (Z : ℝ) :
    Tendsto (fun R => gradShafranovResidual (gsSquaredFlux ψ₀ u)
      (gsAxisToroidalProfile ψ₀ g) p μ (R, Z) / R ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (gsNormalizedAxisResidual ψ₀ μ u g p (0, Z))) := by
  sorry

end Coelestis.Plasma
