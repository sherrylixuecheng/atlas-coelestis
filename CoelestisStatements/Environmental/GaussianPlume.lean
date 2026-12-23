import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Gaussian plume from a continuous elevated point source over reflecting ground

A continuous point source of strength `Q` (mass per time) sits at height `H` above flat ground,
in a steady wind of constant speed `u` along `x`. Turbulent mixing across the wind is modelled by
constant eddy diffusivities `K_y` (crosswind) and `K_z` (vertical); along-wind diffusion is
neglected against advection (slender-plume approximation). The steady concentration then obeys
`u ∂c/∂x = K_y ∂²c/∂y² + K_z ∂²c/∂z²` for `x > 0`, the ground `z = 0` is perfectly reflecting
(`∂c/∂z = 0` there), and the mass flux through every cross-wind half-plane above ground equals `Q`.

The Gaussian plume with an image source at `z = −H` is
`c(x, y, z) = Q / (4π x √(K_y K_z)) · exp(−u y² / (4 K_y x))
    · [exp(−u (z − H)² / (4 K_z x)) + exp(−u (z + H)² / (4 K_z x))]`,
i.e. the textbook form `Q / (2π u σ_y σ_z) · e^{−y²/2σ_y²} (e^{−(z−H)²/2σ_z²} + e^{−(z+H)²/2σ_z²})`
with `σ_y² = 2 K_y x / u`, `σ_z² = 2 K_z x / u`. In this file it is assembled from
`plumePrefactor` (`Q / (4π x √(K_y K_z))`), `gaussFactor u K b x w = exp(−u (w − b)² / (4 K x))`
and `verticalFactor` (the source and image factors).

Setting and assumptions, as explicit hypotheses: `x > 0` (downwind), `K_y, K_z > 0`; for the mass
flux also `u > 0`. The PDE and the reflection condition hold for every `u` and `H`.

Results:
* `plume_advectionDiffusion`: `u ∂ₓc = K_y ∂²_y c + K_z ∂²_z c` at every point with `x > 0`.
* `plume_groundReflection`: `∂_z c(x, y, 0) = 0` (zero flux through the ground).
* `plume_massFlux`: `∫_ℝ ∫_{z > 0} u c(x, y, z) dz dy = Q` for every `x > 0`.

Version: constant wind and constant eddy diffusivities (so `σ² ∝ x`), perfectly reflecting
ground via one image source, along-wind diffusion neglected.

Proof sketch. Each one-dimensional factor `x^{-1/2} exp(−u w²/(4Kx))` solves
`u ∂ₓ = K ∂²_w`; the product of the two factors and the prefactor `1/x` combine by the product
rule, which reduces the PDE to a rational identity in the exponential factors. The reflection
condition follows from the symmetry of the source and image factors at `z = 0`. For the mass flux,
the image half-line integral is reflected (`z ↦ −z`) onto `(−∞, 0]`, so the vertical integral is a
full Gaussian integral, and the two Gaussian integrals `√(4πKx/u)` cancel the prefactor.

Not covered: empirical (Pasquill–Gifford) dispersion curves `σ(x)`, plume rise, along-wind
diffusion, ground deposition or absorption, inversion lids (multiple images), time-dependent
releases, uniqueness of the solution and the behaviour as `x → 0⁺`.

Sources (pending verification): Sutton, *Micrometeorology* (1953); Pasquill, *Meteorol. Mag.* 90,
33 (1961); Seinfeld & Pandis, *Atmospheric Chemistry and Physics*, ch. 18 (Gaussian plume
equation and its derivation from the advection–diffusion equation).

Catalogue id: EG-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

open Real Set MeasureTheory

/-- One Gaussian factor of the plume, `exp(−u (w − b)² / (4 K x))`. -/
noncomputable def gaussFactor (u K b x w : ℝ) : ℝ :=
  Real.exp (-(u * (w - b) ^ 2 / (4 * K * x)))

/-- The plume prefactor `Q / (4π x √(K_y K_z))`. -/
noncomputable def plumePrefactor (Q Ky Kz x : ℝ) : ℝ :=
  Q / (4 * π * x * √(Ky * Kz))

/-- Vertical factor: source at height `H` plus its image at `−H`. -/
noncomputable def verticalFactor (u Kz H x z : ℝ) : ℝ :=
  gaussFactor u Kz H x z + gaussFactor u Kz (-H) x z

/-- The Gaussian plume concentration `c(x, y, z)` with ground reflection. -/
noncomputable def plumeConcentration (Q u Ky Kz H x y z : ℝ) : ℝ :=
  plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y * verticalFactor u Kz H x z

/-- **Advection–diffusion equation.** For `x > 0` and positive eddy diffusivities the Gaussian
plume satisfies `u ∂c/∂x = K_y ∂²c/∂y² + K_z ∂²c/∂z²`. -/
theorem plume_advectionDiffusion (Q u Ky Kz H : ℝ) (hKy : 0 < Ky) (hKz : 0 < Kz) {x : ℝ}
    (hx : 0 < x) (y z : ℝ) :
    u * deriv (fun x' => plumeConcentration Q u Ky Kz H x' y z) x =
      Ky * deriv (fun y' => deriv (fun y'' => plumeConcentration Q u Ky Kz H x y'' z) y') y +
        Kz * deriv (fun z' => deriv (fun z'' => plumeConcentration Q u Ky Kz H x y z'') z') z := by
  sorry

/-- **Reflecting ground.** The vertical derivative of the plume vanishes at ground level,
`∂c/∂z (x, y, 0) = 0`: no mass crosses the ground. -/
theorem plume_groundReflection (Q u Ky Kz H x y : ℝ) :
    deriv (fun z => plumeConcentration Q u Ky Kz H x y z) 0 = 0 := by
  sorry

/-- **Mass conservation.** For `u, K_y, K_z > 0` the downwind mass flux through every
cross-wind half-plane above the ground equals the source strength:
`∫_ℝ ∫_{z > 0} u c(x, y, z) dz dy = Q` for every `x > 0`. -/
theorem plume_massFlux (Q u Ky Kz H : ℝ) (hu : 0 < u) (hKy : 0 < Ky) (hKz : 0 < Kz) {x : ℝ}
    (hx : 0 < x) :
    ∫ y, ∫ z in Ioi 0, u * plumeConcentration Q u Ky Kz H x y z = Q := by
  sorry

end Coelestis.Environmental
