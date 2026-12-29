import CoelestisStatements.Microstructure.MullinsSekerkaLinearizedMode
import CoelestisStatements.Microstructure.MullinsSekerkaMovingChartFlux

/-!
# MK-12 · Normal flux from the actual moving exterior

The quasistatic disturbance is separated in one angular eigenmode. At each
nearby shape the radial factor is harmonic, decays at infinity, and is
continuous from the exterior at the displaced radius. At the selected chart
point the concentration has the radial base plus this disturbance and obeys
Gibbs–Thomson on the displaced surface.

Uniqueness of the exterior Euler equation selects the decaying power. Its
smooth local extension permits the moving-chart flux calculation, whose radial
derivative agrees with that of the physical field taken from the exterior.
The angular regularity, frozen-radius geometry and single-mode scope are
those of the moving-chart result.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- The normal velocity evaluated with the radial derivative from the exterior. -/
noncomputable def mullinsSekerkaMovingExteriorVelocity (R M : ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ) : ℝ :=
  let s := R + e * h 0 0
  let p := e * deriv (fun x => h x 0) 0
  let q := e * deriv (fun y => h 0 y) 0
  M * (mullinsSekerkaChartNormal s p q ⬝ᵥ
    ![mullinsSekerkaChartGradient u e s 0, mullinsSekerkaChartGradient u e s 1,
      derivWithin (fun r => u e r 0 0) (Ici s) s])

/-- The harmonic, decaying separated disturbance gives the mode growth
rate with a one-sided radial derivative on the moving surface. -/
theorem mullinsSekerka_moving_exterior_velocity_mode_deriv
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
    (hT₁ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 0) 0)
    (hT₂ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 1) 0) :
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M h u)
      (h 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

end Coelestis.Microstructure
