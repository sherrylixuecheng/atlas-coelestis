import CoelestisStatements.Astrophysics.BondiMonatomicDerivativeLimit

/-!
# AC-56 · Compact convergence of the second radial derivatives of Bondi inflow

In steady spherical Newtonian Bondi accretion at fixed point-mass and ambient parameters,
differentiate the subsonic wind and mass identities in a neighborhood of a positive radius.
This proves existence of both second radial derivatives there from classical first regularity.
On any compact interval with positive lower endpoint, the polytropic sonic radius is
eventually below the interval as γ approaches 5/3 from below. The second derivative formulas
are continuous in the converging fields and first derivatives there. The theorem concerns
compact positive-radius intervals, with no estimate at the origin or across the sonic point.
Catalogue id AC-56. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Second radial density and inward-speed derivatives computed from the local subsonic
wind and mass equations, using the field values and first derivatives. -/
noncomputable def bondiSubsonicFieldSecondDerivatives (p : BondiPhysicalParameters)
    (γ r d u d' u' : ℝ) : ℝ × ℝ :=
  let a := bondiSoundSq γ p.c p.ρinf d
  let a' := (γ - 1) * a * (d' / d)
  let n := 2 * a * r - p.G * p.M
  let n' := 2 * a' * r + 2 * a
  let q := r ^ 2 * (u ^ 2 - a)
  let q' := 2 * r * (u ^ 2 - a) + r ^ 2 * (2 * u * u' - a')
  let u'' := ((u' * n + u * n') * q - u * n * q') / q ^ 2
  let d'' := -d' * (2 / r + u' / u) -
    d * (-2 / r ^ 2 + (u'' * u - u' * u') / u ^ 2)
  (d'', u'')

/-- The local expressions are actual derivatives of the first radial derivatives in
strictly subsonic classical steady flow at positive radius. -/
theorem bondi_subsonic_field_second_derivatives_at (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 1 < γ) (Mdot : ℝ) (ρ v : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hFields : ∀ s > 0, 0 < ρ s ∧ 0 < v s ∧ DifferentiableAt ℝ ρ s ∧ DifferentiableAt ℝ v s)
    (hFlux : ∀ s > 0, 4 * Real.pi * s ^ 2 * ρ s * v s = Mdot)
    (hBern : ∀ s > 0, v s ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ s) / (γ - 1) -
      p.G * p.M / s = p.c ^ 2 / (γ - 1))
    (hSub : v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r)) :
    let d₂ := bondiSubsonicFieldSecondDerivatives p γ r (ρ r) (v r) (deriv ρ r) (deriv v r)
    HasDerivAt (deriv ρ) d₂.1 r ∧ HasDerivAt (deriv v) d₂.2 r := by
  sorry

/-- The second radial derivatives of the selected critical fields converge uniformly
to the monatomic second derivatives on every closed interval bounded away from zero. -/
theorem bondi_second_radial_derivatives_uniformly_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (deriv (ρ γ)) r, deriv (deriv (v γ)) r))
      (fun r => (deriv (deriv ρ₀) r, deriv (deriv v₀) r)) (𝓝[<] (5 / 3 : ℝ)) (Icc a b) := by
  sorry

end Coelestis.Astrophysics
