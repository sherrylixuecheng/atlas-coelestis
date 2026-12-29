import CoelestisStatements.Plasma.GradShafranovAxisExtension
import CoelestisStatements.Plasma.GradShafranovOpenRegion

/-!
# Cartesian Grad–Shafranov equilibrium on regions meeting the axis (PL-11)

Take the squared-radius flux `ψ(R,Z) = ψ₀ + R² u(R²,Z)` and toroidal
profile `F(s) = (s - ψ₀) g(s)`, with C² `u`, C¹ `g` and pressure profile
`p`, and positive permeability. On the positive-radius part of an open
Cartesian region, require the lifted flux to be nonconstant on every
contained ball. The denominator-free field then satisfies Cartesian force
balance on the entire region exactly when the scalar Grad–Shafranov equation
holds at its positive-radius points.

The field and curl agree with the positive-radius formulas there. At axis
points the field and curl are axial and the pressure gradient vanishes.
The theorem prescribes the profiles and gives no scalar equation at radius
zero or solution of a boundary-value problem.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

/-- For the regular squared-radius field, force balance on the entire open region
is equivalent to the scalar equation on its positive-radius part. -/
theorem gradShafranov_axis_regular_equilibrium_iff_on_open_region
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2)) :
    (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i) ↔
    (∀ x ∈ Ω ∩ {x | 0 < cylRadius x},
      gradShafranovResidual (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) p μ
        (cylRadius x, x 2) = 0) := by
  sorry

end Coelestis.Plasma
