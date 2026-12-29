import CoelestisStatements.Microstructure.MullinsSekerkaExteriorThreshold

/-!
# MK-12 · First-order Gibbs–Thomson residual at every nonpolar sectoral point

Mullins and Sekerka (1963), `mullins1963morphological`,
doi:10.1063/1.1702607, supply the one-sided quasistatic setting.
The local orthonormal radial chart is rotated to the selected point
before computing exact radial-graph curvature. Its diagonal Hessian
trace realizes the spherical angular Laplacian of the sectoral mode.

For the same exterior field whose amplitude is fixed at the reference
equator, the Gibbs–Thomson residual at each nonpolar point has zero
first variation. The result concerns the frozen reference sphere and
linearization in the shape parameter.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- Pull back the sectoral field to the outward orthonormal radial chart at
spherical coordinates `a = cos θ`, `b = φ`, with `|a| < 1`. -/
noncomputable def mullinsSekerkaSectoralLocalProfile (m : ℕ) (a b x y : ℝ) : ℝ :=
  let ρ := Real.sqrt (1 - a ^ 2)
  let z := Real.sqrt (1 - x ^ 2 - y ^ 2)
  mullinsSekerkaSectoral m (a * z - ρ * x) (b + Real.arctan (y / (ρ * z + a * x)))

/-- Gibbs–Thomson residual of the sectoral exterior field evaluated at the
displaced interface at a nonpolar point. -/
noncomputable def mullinsSekerkaSectoralGibbsThomsonResidual
    (m : ℕ) (Δ Γ R a b e : ℝ) : ℝ :=
  let Y := mullinsSekerkaSectoral m
  let H := mullinsSekerkaSectoralLocalProfile m a b
  mullinsSekerkaSectoralExteriorField m Δ Γ R e (R + e * Y a b) a b -
    Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * H x y)

/-- The two orthonormal chart directions reproduce the angular Laplacian. -/
theorem mullinsSekerka_sectoral_local_chart_laplace (m : ℕ) (a b : ℝ)
    (ha : 0 < 1 - a ^ 2) :
    let H := mullinsSekerkaSectoralLocalProfile m a b
    ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) ∧
    H 0 0 = mullinsSekerkaSectoral m a b ∧
    iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 =
      mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral m) a b := by
  sorry

/-- The reference-equator amplitude cancels first-order Gibbs–Thomson
residual at every nonpolar point of the same sectoral disturbance. -/
theorem mullinsSekerka_sectoral_gibbs_thomson_first_variation
    (m : ℕ) (Δ Γ R a b : ℝ) (hm : 0 < m) (hR : 0 < R) (ha : 0 < 1 - a ^ 2) :
    HasDerivAt (mullinsSekerkaSectoralGibbsThomsonResidual m Δ Γ R a b) 0 0 := by
  sorry

end Coelestis.Microstructure
