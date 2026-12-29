import Conjectures.PerdewSunFx.N2Bridge.SphereProjection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Gauss flux of a point charge through a sphere, charge anywhere (EL-02, EL-47)

**Theory.** Gauss's law in integral form for a point charge and a curved closed surface: the
outward flux of the Coulomb field `E(y) = q (y − r₀) / (4π ε ‖y − r₀‖³)` through the sphere
`‖y‖ = R` is `q/ε` when the charge is inside (`‖r₀‖ < R`) and `0` when it is outside
(`‖r₀‖ > R`). This extends EL-47 (centred sphere) to every position of the charge off the
sphere.

**Setting.** Euclidean space `ℝ³`; the sphere is parametrised by the unit sphere, `y = R n`, with
outward normal `n` and area element `R² dΩ`, `dΩ` the surface measure `volume.toSphere` (total
mass `4π`). `ε > 0`, `R > 0`; the charge is not on the sphere (`‖r₀‖ ≠ R`). The section
`RadialSurface` at the end extends the enclosed-charge case to every star-shaped `C¹` closed
surface (solid-angle argument). Not covered: the charge on the sphere, closed surfaces that a ray
from the charge meets more than once, and a charge outside a non-spherical surface (these need a
divergence theorem on bounded `C¹` domains).

**Proof.** With `ρ = ‖r₀‖`, `w = r₀/ρ` and `u = n · w`, the normal component is
`R² (R − ρu) / (R² − 2Rρu + ρ²)^{3/2}` times `q/(4πε)`, a function of `u` alone, so Archimedes'
hat-box theorem (FormalChem `PerdewSunFx.N2.sphereArea_integral_inner`) reduces the flux to
`2π ∫_{−1}^{1}` (the profile is clamped to `[−1, 1]` to make it continuous on `ℝ`). With
`D(u) = R² − 2Rρu + ρ²`, an antiderivative of `(R − ρu)/D^{3/2}` is `(Ru − ρ)/(R² √D)`, valid for
every `ρ ≥ 0` (a centred charge needs no separate case: any unit axis works); at `u = ±1`,
`√D = |R ∓ ρ|`, which gives `2/R²` inside and `0` outside.

Catalogue: extension of EL-02 (host entry to be decided by the owner; see R-EL02/REPORT.md).
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
open scoped RealInnerProductSpace

/-- Outward flux of the Coulomb field of a charge `q` at `r₀` through the sphere of radius `R`
about the origin: `∫_{S²} R² E(R n) · n dΩ`. -/
noncomputable def sphereCoulombFlux (q ε R : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n.val - r₀‖ ^ 3)) • (R • n.val - r₀), n.val⟫
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

-- ==== appended: R-EL02 contract definitions (Claude Opus 5.5 medium, 2026-12-26); see the
-- RadialSurface section at the end. Placed here, before any proof-only definition. ====

section RadialSurfaceDefs

open Matrix

/-- Unit radial direction `n(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` in spherical angles. -/
noncomputable def sphDir (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The surface `σ(θ, φ) = h(θ, φ) n(θ, φ)`, a radial graph over the sphere of directions about
the charge at the origin. -/
noncomputable def radialSurface (h : ℝ → ℝ → ℝ) (θ φ : ℝ) : Fin 3 → ℝ :=
  h θ φ • sphDir θ φ

/-- Dimensionless Coulomb field `x/|x|³` of a unit charge at the origin, with the Euclidean
length `|x| = √(x · x)`. -/
noncomputable def coulombField3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (x ⬝ᵥ x) ^ 3)⁻¹ • x

/-- Flux of `x/|x|³` through the parametrised surface `σ = radialSurface h`, oriented by
`∂θσ × ∂φσ`: `∫_0^π ∫_0^{2π} E(σ) · (∂θσ × ∂φσ) dφ dθ`. -/
noncomputable def radialSurfaceFlux (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    coulombField3 (radialSurface h θ φ) ⬝ᵥ
      (deriv (fun t => radialSurface h t φ) θ ⨯₃ deriv (fun t => radialSurface h θ t) φ)

end RadialSurfaceDefs

/-- **Gauss's law through a sphere, charge inside or outside.** For `ε > 0`, `R > 0` and a
charge at `r₀` with `‖r₀‖ ≠ R`, the outward flux through the sphere `‖y‖ = R` is `q/ε` if the
charge is inside and `0` if it is outside. -/
theorem sphereCoulombFlux_eq {q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hne : ‖r₀‖ ≠ R) :
    sphereCoulombFlux q ε R r₀ = if ‖r₀‖ < R then q / ε else 0 := by
  sorry

/-- Inside: the flux through a sphere enclosing the charge is `q/ε`. -/
theorem sphereCoulombFlux_inside {q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hin : ‖r₀‖ < R) : sphereCoulombFlux q ε R r₀ = q / ε := by
  sorry

/-- Outside: the flux through a sphere not enclosing the charge is `0`. -/
theorem sphereCoulombFlux_outside {q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hout : R < ‖r₀‖) : sphereCoulombFlux q ε R r₀ = 0 := by
  sorry

-- ==== appended: R-EL02 (Claude Opus 5.5 medium, 2026-12-26) ====

/-!
## EL-02 restore: Gauss flux through a star-shaped `C¹` closed surface

The solid-angle argument for Gauss's law. A closed surface that every ray from the charge (at the
origin) meets once is a radial graph `σ(θ, φ) = h(θ, φ) n(θ, φ)` over the spherical angles, with
`n = (sin θ cos φ, sin θ sin φ, cos θ)` and `h > 0`. Its flux is the parametric surface integral
`∫_0^π ∫_0^{2π} E(σ) · (∂θσ × ∂φσ) dφ dθ` (orientation `∂θσ × ∂φσ`, outward), with no surface
measure theory beyond iterated interval integrals.

* `radialSurface_flux_density`: for `h` positive and `C¹`, the integrand is `sin θ` for every `h`:
  with `∂θσ = h_θ n + h n_θ` and `∂φσ = h_φ n + h n_φ`, the terms containing `n` drop out of the
  triple product with `σ = h n`, `n · (n_θ × n_φ) = sin θ`, and `|σ|³ = h³` cancels `h³`.
* `radialSurfaceFlux_eq`: the flux is `∫_0^π ∫_0^{2π} sin θ = 4π` (full solid angle).
* `starSurfaceFlux_eq`: the same for the closed surface `{g(n) n : |n| = 1}` with `g` `C¹` on `ℝ³`
  and positive on the unit sphere.
* `radialSurfaceFlux_SI`: with the prefactor `q/(4π ε)` the flux is `q/ε`.

Version: unit charge at the origin inside a star-shaped surface; the theorem does not need the
parametrisation to close up (periodicity in `φ` or constancy at the poles), so it covers every
star-shaped closed surface whose radius function is `C¹` in the angles. Not covered: surfaces
that a ray meets more than once, and charges outside a general surface (both need a divergence
theorem on bounded `C¹` domains).
-/

section RadialSurface

open Matrix

/-- The solid-angle identity: for a positive `C¹` radius function, the flux density
`E(σ) · (∂θσ × ∂φσ)` of the unit charge through the radial graph is `sin θ`, the density of solid
angle, whatever `h` is. -/
theorem radialSurface_flux_density {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hpos : ∀ θ φ, 0 < h θ φ) (θ φ : ℝ) :
    coulombField3 (radialSurface h θ φ) ⬝ᵥ
      (deriv (fun t => radialSurface h t φ) θ ⨯₃ deriv (fun t => radialSurface h θ t) φ) =
      Real.sin θ := by
  sorry

/-- **Gauss's law through a star-shaped `C¹` surface.** For a positive `C¹` radius function `h`,
the flux of `x/|x|³` through the radial graph `σ = h n` over `0 ≤ θ ≤ π`, `0 ≤ φ ≤ 2π` is `4π`,
the full solid angle, independently of `h`. -/
theorem radialSurfaceFlux_eq {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hpos : ∀ θ φ, 0 < h θ φ) : radialSurfaceFlux h = 4 * Real.pi := by
  sorry

/-- **Gauss's law for a closed star-shaped `C¹` surface.** If `g` is `C¹` on `ℝ³` and positive on
the unit sphere, the closed surface `{g(n) n : |n| = 1}` around the unit charge at the origin,
parametrised by spherical angles, carries flux `4π`. -/
theorem starSurfaceFlux_eq {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hpos : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → 0 < g x) :
    radialSurfaceFlux (fun θ φ => g (sphDir θ φ)) = 4 * Real.pi := by
  sorry

/-- With the Coulomb prefactor `q/(4π ε)` and `ε > 0`, the flux through the star-shaped surface
is `q/ε`. -/
theorem radialSurfaceFlux_SI {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hpos : ∀ θ φ, 0 < h θ φ) (q ε : ℝ) (hε : 0 < ε) :
    q / (4 * Real.pi * ε) * radialSurfaceFlux h = q / ε := by
  sorry

end RadialSurface

end Coelestis.Electromagnetism
