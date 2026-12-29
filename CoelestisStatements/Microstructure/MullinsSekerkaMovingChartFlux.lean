import CoelestisStatements.Microstructure.MullinsSekerkaMovingMode
import CoelestisStatements.Microstructure.MullinsSekerkaRadialGraphCurvature

/-!
# MK-12 · Nonaxisymmetric moving-interface Gibbs–Thomson and flux variation

At the centre of an orthonormal sphere chart the displaced interface is the
radial graph R + e h, with R > 0 and C² profile h. The concentration is a
local family in the perturbation parameter e, the radial coordinate, and
the two sphere chart coordinates. At the moving chart centre its radial
slice has the decaying mode profile and its trace obeys Gibbs–Thomson.
At e = 0 the interface trace is constant in both angular directions.
The transverse components of its gradient along the moving interface
are differentiable in e. The spherical Laplacian at the chart centre
obeys the eigenprofile condition for degree m+1.

The chart curvature variation determines the change of the boundary
trace. The unit normal's radial component is stationary at the sphere,
and its two transverse components multiply gradients that vanish there.
Consequently the normal-velocity variation is the displaced radial
gradient variation multiplied by the one-sided conversion factor M.
Using the exterior power derivative yields the mode growth rate of MK-23.

This is a local frozen-radius result for the prescribed radial mode slice.
Global harmonic continuation and a general moving-boundary evolution
remain separate.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- Outward unit normal of the radial surface jet with radius s and
transverse derivatives p and q. -/
noncomputable def mullinsSekerkaChartNormal (s p q : ℝ) : Fin 3 → ℝ :=
  let W := Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2)
  ![-p / W, -q / W, s / W]

/-- Physical gradient components in the sphere chart at its centre:
the two angular derivatives have the metric factor 1/r. -/
noncomputable def mullinsSekerkaChartGradient (u : ℝ → ℝ → ℝ → ℝ → ℝ)
    (e r : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun x => u e r x 0) 0 / r, deriv (fun y => u e r 0 y) 0 / r,
    deriv (fun s => u e s 0 0) r]

/-- One-sided normal velocity at the centre of the displaced interface. -/
noncomputable def mullinsSekerkaMovingChartVelocity (R M : ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ) : ℝ :=
  let s := R + e * h 0 0
  let p := e * deriv (fun x => h x 0) 0
  let q := e * deriv (fun y => h 0 y) 0
  M * (mullinsSekerkaChartNormal s p q ⬝ᵥ mullinsSekerkaChartGradient u e s)

/-- The chosen normal is the normalized, outward oriented cross product
of the radial chart tangents at a positive radius. -/
theorem mullinsSekerka_chart_normal_cross (s p q : ℝ) (hs : 0 < s) :
    let n := (![s, 0, p] : Fin 3 → ℝ) ⨯₃ ![0, s, q]
    mullinsSekerkaChartNormal s p q = fun i => n i / Real.sqrt (n ⬝ᵥ n) := by
  sorry

/-- For a radial base field, the normal tilt contributes no first-order
flux term, even with two independent transverse gradient components. -/
theorem mullinsSekerka_chart_normal_flux_deriv (R a p q g' : ℝ) (hR : 0 < R)
    (T₁ T₂ g : ℝ → ℝ) (hT₁ : DifferentiableAt ℝ T₁ 0) (hT₂ : DifferentiableAt ℝ T₂ 0)
    (hT₁Zero : T₁ 0 = 0) (hT₂Zero : T₂ 0 = 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun e => mullinsSekerkaChartNormal (R + e * a) (e * p) (e * q)
      ⬝ᵥ ![T₁ e, T₂ e, g e]) g' 0 := by
  sorry

/-- For a local decaying mode slice and its actual Gibbs–Thomson trace,
the exterior normal-velocity variation gives the MK-23 mode exponent. -/
theorem mullinsSekerka_moving_chart_velocity_mode_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ) (hR : 0 < R) (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0))
    (hMode : iteratedDeriv 2 (fun v => h v 0) 0 + iteratedDeriv 2 (fun v => h 0 v) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * h 0 0)
    (hRadial : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 (R + e * h 0 0),
      u e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + A e * ((R + e * h 0 0) / r) ^ (m + 2))
    (hTrace : ∀ᶠ e in 𝓝 (0 : ℝ), u e (R + e * h 0 0) 0 0 =
      Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * h x y))
    (hRadialBase : ∀ x y, u 0 R x y = 2 * Γ / R)
    (hT₁ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 0) 0)
    (hT₂ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 1) 0) :
    HasDerivAt (mullinsSekerkaMovingChartVelocity R M h u)
      (h 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

end Coelestis.Microstructure
