import CoelestisStatements.Microstructure.MullinsSekerkaMovingExteriorFlux

/-!
# MK-12 · Moving normal flux with continuous tangential components

At a radial base state the tangential gradient vanishes. The tangential
components of the moving normal are proportional to the shape parameter.
Consequently, continuity of the tangential gradient already makes their
contribution little-o of that parameter. The flux derivative depends only
on the radial slice, with its derivative taken from the moving exterior.

Applying the exterior mode law to the angularly constant extension of the
radial slice then transfers the first variation to the original field.
The separated harmonic exterior and frozen reference radius are explicit
hypotheses of the mode law.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- The exterior normal flux and the flux computed from its radial slice
have the same first derivative at a radial base state, even with merely
continuous tangential gradient components. -/
theorem mullinsSekerka_exterior_velocity_radial_slice_deriv_iff
    (R M : ℝ) (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (hR : 0 < R)
    (hT₁Zero : mullinsSekerkaChartGradient u 0 R 0 = 0)
    (hT₂Zero : mullinsSekerkaChartGradient u 0 R 1 = 0)
    (hT₁ : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 0) 0)
    (hT₂ : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 1) 0) :
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M h u) c 0 ↔
      HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M h (fun e r _ _ => u e r 0 0)) c 0 := by
  sorry

/-- The separated exterior growth law with continuous transverse
gradient components along the moving boundary. -/
theorem mullinsSekerka_moving_exterior_velocity_mode_deriv_of_continuous
    (m : ℕ) (Δ Γ R M : ℝ) (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (a b : ℝ)
    (hR : 0 < R) (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0))
    (hMode : iteratedDeriv 2 (fun v => h v 0) 0 + iteratedDeriv 2 (fun v => h 0 v) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * h 0 0)
    (hY : mullinsSekerkaAngularLaplace Y a b =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y a b)
    (hY0 : Y a b ≠ 0)
    (hExterior : ∀ᶠ e in 𝓝 (0 : ℝ),
      let s := R + e * h 0 0
      (∀ r ≥ s, u e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + F e r * Y a b) ∧
      (∀ r > s, DifferentiableAt ℝ (F e) r) ∧
      (∀ r > s, DifferentiableAt ℝ (deriv (F e)) r) ∧
      (∀ r > s,
        r ^ 2 * deriv (deriv fun t => F e t * Y a b) r +
          2 * r * deriv (fun t => F e t * Y a b) r +
          mullinsSekerkaAngularLaplace (fun x y => F e r * Y x y) a b = 0) ∧
      Tendsto (F e) atTop (𝓝 0) ∧ ContinuousWithinAt (F e) (Ici s) s)
    (hTrace : ∀ᶠ e in 𝓝 (0 : ℝ), u e (R + e * h 0 0) 0 0 =
      Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * h x y))
    (hRadialBase : ∀ x y, u 0 R x y = 2 * Γ / R)
    (hT₁ : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 0) 0)
    (hT₂ : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 1) 0) :
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M h u)
      (h 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

end Coelestis.Microstructure
