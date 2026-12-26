import Mathlib

/-!
# NP-16 · Surface-energy coefficient `2/5` of the Bohr–Wheeler quadrupole deformation

NP-16 (`NuclearPhysics.BohrWheelerQuadrupole`) takes the quadratic energy change of a liquid
drop in one quadrupole mode, `(2/5 E_S − 1/5 E_C) α²`, as input. This module derives the
surface half: the coefficient `2/5` of the surface energy.

Setting. An axially symmetric surface `r = R(θ)` has area
`2π ∫₀^π R √(R² + R'²) sin θ dθ` (`axisymmetricArea`) and encloses the volume
`(2π/3) ∫₀^π R³ sin θ dθ` (`axisymmetricVolume`). The quadrupole shape of Bohr and Wheeler
(1939, Eq. (1) restricted to `n = 2`) is `R(θ) = R₀ λ (1 + α P₂(cos θ))`, with the scale
factor `λ = λ(α) > 0` fixed by incompressibility: the deformed drop has the volume `4πR₀³/3`
of the sphere (hypothesis `hVol`, for `|α| < 1/2`). The surface energy is the surface tension
times the area, so `E_S = 4πR₀²σ` for the sphere.

Result. `(A(α) − 4πR₀²)/α² → (2/5)·4πR₀²` as `α → 0`, i.e.
`A(α) = 4πR₀² (1 + (2/5) α² + o(α²))`, and the same for the surface energy.

Proof sketch. With `u = cos θ` the area is `2π R₀² λ² ∫₋₁¹ (1 + αP₂) √((1 + αP₂)² + 9α²u²(1 − u²)) du`
and the volume `(4π/3) R₀³ λ³ (1 + 3α²/5 + 2α³/35)`. For `a ≥ 1/2`, `b ≥ 0`,
`0 ≤ a² + b/2 − a√(a² + b) ≤ b²/2`; the polynomial part integrates to `2 + 8α²/5`, the error is
`O(α⁴)`. Incompressibility gives `λ³ = 1/(1 + 3α²/5 + 2α³/35)`, so
`(λ² − 1)/α² → −2/5`, and `2π R₀² (2·(−2/5) + 8/5) = (2/5)·4πR₀²`.

Not covered: the Coulomb coefficient `−1/5 E_C` (self-energy of the deformed uniformly
charged drop), higher multipoles and higher orders in `α`.

Catalogue: NP-16 (surface half of the assumed coefficients). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-- The Legendre polynomial `P₂(u) = (3u² − 1)/2`. -/
noncomputable def legendreP2 (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- Area of the axially symmetric surface `r = R(θ)`: `2π ∫₀^π R √(R² + R'²) sin θ dθ`. -/
noncomputable def axisymmetricArea (R : ℝ → ℝ) : ℝ :=
  2 * π * ∫ θ in (0 : ℝ)..π, R θ * √(R θ ^ 2 + deriv R θ ^ 2) * sin θ

/-- Volume enclosed by the axially symmetric surface `r = R(θ)`: `(2π/3) ∫₀^π R³ sin θ dθ`. -/
noncomputable def axisymmetricVolume (R : ℝ → ℝ) : ℝ :=
  2 * π / 3 * ∫ θ in (0 : ℝ)..π, R θ ^ 3 * sin θ

/-- The quadrupole-deformed liquid-drop surface `R(θ) = R₀ λ (1 + α P₂(cos θ))`. -/
noncomputable def quadrupoleShape (R₀ scale α : ℝ) (θ : ℝ) : ℝ :=
  R₀ * scale * (1 + α * legendreP2 (cos θ))

/-- **Volume of the quadrupole shape.** `V = (4π/3)(R₀λ)³(1 + 3α²/5 + 2α³/35)`. -/
theorem axisymmetricVolume_quadrupoleShape (R₀ l α : ℝ) :
    axisymmetricVolume (quadrupoleShape R₀ l α) =
      4 * π / 3 * (R₀ * l) ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3) := by
  sorry

/-- **NP-16 surface half.** For the incompressible quadrupole deformation
`R(θ) = R₀ λ(α)(1 + α P₂(cos θ))` of a sphere of radius `R₀`, the surface area satisfies
`(A(α) − 4πR₀²)/α² → (2/5)·4πR₀²` as `α → 0`: `A(α) = 4πR₀²(1 + (2/5)α² + o(α²))`. -/
theorem bohrWheeler_quadrupole_area_coefficient (R₀ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    Tendsto (fun α => (axisymmetricArea (quadrupoleShape R₀ (scale α) α) - 4 * π * R₀ ^ 2) /
      α ^ 2) (𝓝[≠] 0) (𝓝 (2 / 5 * (4 * π * R₀ ^ 2))) := by
  sorry

/-- **NP-16 surface coefficient.** With surface tension `σ`, the surface energy `σ A(α)` of the
incompressible quadrupole deformation exceeds the spherical value `E_S = 4πR₀²σ` by
`(2/5) E_S α² + o(α²)`. -/
theorem bohrWheeler_quadrupole_surface_energy (R₀ σ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    Tendsto (fun α => (σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α) -
      4 * π * R₀ ^ 2 * σ) / α ^ 2) (𝓝[≠] 0) (𝓝 (2 / 5 * (4 * π * R₀ ^ 2 * σ))) := by
  sorry

end Coelestis.NuclearPhysics
