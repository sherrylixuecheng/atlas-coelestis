import CoelestisStatements.ChemicalEngineering.TaylorAris
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Taylor–Aris moment balance and shear-moment relaxation (CE-12)

This module removes the two hypotheses `hBalance` and `hRelax` of
`taylor_aris_asymptotic_variance_rate` (CE-12.3) in favour of Aris's radial moment equations.

Setting. A passive solute with molecular diffusivity `D > 0` is carried by steady Poiseuille
flow `u(s) = U + U (1 - 2 s)` in a straight circular tube of radius `a > 0`, written in the
squared normalized radius `s = (r/a)^2 ∈ [0, 1]`. The transverse diffusion operator is
`κ ∂ₛ (s ∂ₛ ·)` with `κ = 4 D / a²`. For the axial moments
`c_p(t, s) = ∫ x^p c(x, s, t) dx` of the concentration, Aris (1956) obtains
`∂ₜ c_p = κ ∂ₛ (s ∂ₛ c_p) + p u c_{p-1} + p (p-1) D c_{p-2}` with no flux at the wall.
Here the zeroth moment is cross-sectionally uniform and normalized, `c₀ ≡ 1` (uniform
release across the section, the case treated by Taylor). The inputs are therefore:

* `c₁` with `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u`,
* `c₂` with `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D`,

each continuous with a continuous time derivative on `(0, ∞) × [0, 1]`, with a radial
derivative continuous on `[0, 1]`, a differentiable radial flux `s ∂ₛ c_p` on `(0, 1)`, and
`∂ₛ c_p = 0` at the wall `s = 1`. The flux vanishes at the axis because `∂ₛ c_p` is bounded
there. The predicate `TaylorArisRadialMoment` collects these conditions.

Results.
* `taylor_aris_moment_balance`: the axial variance `m₂ - m₁²` of the section averages
  satisfies `d/dt (m₂ - m₁²) = 2 (D + ∫ (u - U) c₁ ds)` (this is `hBalance`).
* `taylor_aris_shear_moment_relaxation`: the shear moment `∫ (u - U) c₁ ds` tends to
  `∫ (u - U) B ds`, where `B` is the steady corrector of CE-12.1 (this is `hRelax`).
* `taylor_aris_variance_rate_of_moment_equations`: the variance growth rate tends to
  `2 (D + a² U² / (48 D))`.

Proof sketch. Integrating the moment equations over `[0, 1]` kills the diffusion term by the
wall and axis conditions; this gives `m₁' = U` and `m₂' = 2 U m₁ + 2 ∫ (u - U) c₁ + 2 D`.
For relaxation, `h = c₁ - m₁ - B` has zero mean and solves `∂ₜ h = κ ∂ₛ (s ∂ₛ h)`.
Integration by parts gives `d/dt ∫ h² = -2 κ ∫ s (∂ₛ h)²`. The weighted Poincaré inequality
`∫ h² ≤ ∫ s (∂ₛ h)²` for zero-mean `h` (proved from `h(s) - h(1) = -∫ₛ¹ ∂ₛ h`, the Cauchy–Schwarz
inequality with weight `1/σ`, and `∫₀¹ (-log s) ds = 1`) gives `∫ h² ≤ C e^{-2 κ t}`. The
Cauchy–Schwarz inequality then sends `∫ (u - U) h` to zero.

Not covered: the derivation of the moment equations from the three-dimensional
advection–diffusion equation (differentiation under the axial integral, decay in `x`), a
nonuniform zeroth moment, and convergence of the full concentration profile.

Catalogue: CE-12 (removes `hBalance` and `hRelax` of CE-12.3).
-/

set_option autoImplicit false

open Filter Set Function intervalIntegral
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- Regularity, radial transport equation with source `source`, and the no-flux wall
condition for one axial moment `c` with time derivative `ct` and radial derivative `cs`,
for times `t > 0` and squared normalized radius `s ∈ [0, 1]`. -/
structure TaylorArisRadialMoment (κ : ℝ) (source c ct cs : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (uncurry c) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  cont_t : ContinuousOn (uncurry ct) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  hasDerivAt_t : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => c τ s) (ct t s) t
  cont_s : ∀ t : ℝ, 0 < t → ContinuousOn (cs t) (Icc (0 : ℝ) 1)
  hasDerivAt_s : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (c t) (cs t s) s
  flux_differentiable : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ (fun σ => σ * cs t σ) s
  transport : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1,
    ct t s = κ * deriv (fun σ => σ * cs t σ) s + source t s
  wall : ∀ t : ℝ, 0 < t → cs t 1 = 0

/-- **Moment balance.** Integrating Aris's first and second radial moment equations over the
cross-section gives the time derivative of the axial variance of the section averages:
`d/dt (m₂ - m₁²) = 2 (D + ∫ (u - U) c₁ ds)`. This is the hypothesis `hBalance` of CE-12.3. -/
theorem taylor_aris_moment_balance {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₁ c₁t c₁s c₂ c₂t c₂s : ℝ → ℝ → ℝ}
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ s => U + taylorArisShear U s)
      c₁ c₁t c₁s)
    (h₂ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D) c₂ c₂t c₂s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => (∫ s in (0 : ℝ)..1, c₂ τ s) - (∫ s in (0 : ℝ)..1, c₁ τ s) ^ 2)
      (2 * (D + ∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s)) t := by
  sorry

/-- **Shear-moment relaxation.** For Aris's first radial moment equation with a uniform
zeroth moment, the shear moment `∫ (u - U) c₁ ds` tends to its steady corrector value.
This is the hypothesis `hRelax` of CE-12.3. The deviation `c₁ - m₁ - B` decays in `L²`
at rate `e^{-4 D t / a²}` by the weighted Poincaré inequality. -/
theorem taylor_aris_shear_moment_relaxation {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₁ c₁t c₁s : ℝ → ℝ → ℝ}
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ s => U + taylorArisShear U s)
      c₁ c₁t c₁s) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s)) := by
  sorry

/-- **Taylor–Aris variance rate from the moment equations.** For a uniform release, Aris's
first and second radial moment equations imply that the axial variance growth rate tends to
`2 (D + a² U² / (48 D))`. This is CE-12.3 with `hBalance` and `hRelax` discharged. -/
theorem taylor_aris_variance_rate_of_moment_equations {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₁ c₁t c₁s c₂ c₂t c₂s : ℝ → ℝ → ℝ}
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ s => U + taylorArisShear U s)
      c₁ c₁t c₁s)
    (h₂ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D) c₂ c₂t c₂s) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, c₂ t s) - (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

end Coelestis.ChemicalEngineering
