import CoelestisStatements.SoftMatter.HelfrichRoundSphereGaussBonnet

/-!
# PS-20 · Radial stationarity of the round-sphere Helfrich energy

A round membrane of positive radius `r` has twice its mean curvature `2/r`, area `4πr²`,
and enclosed volume `4πr³/3`. Use this convention for the spontaneous curvature `c₀`, and
write `Δp = p_ext − p_int` so the pressure work is `+Δp V`. The bending modulus `κ`, Gaussian
modulus `κG`, and surface tension `σ` are constant along the radial variation.

The existing intrinsic round-sphere curvature integral makes the Gaussian contribution constant.
Simplifying the remaining energy and differentiating in the radius gives the spherical balance
`Δp r² + 2σr − κ c₀(2 − c₀r) = 0`. This is a radial variation of round spheres with fixed
coefficients. General normal variations, stability, and thermal fluctuations are outside its scope.

Source model: Helfrich (1973), DOI `10.1515/znc-1973-11-1209`.
Catalogue id: PS-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Filter MeasureTheory
open scoped Topology

/-- Round-sphere curvature energy with surface tension and pressure work. -/
noncomputable def helfrichSphereRadialEnergy (κ κG c₀ σ Δp r : ℝ) : ℝ :=
  (4 * Real.pi * r ^ 2) * (κ / 2 * (2 / r - c₀) ^ 2 + σ) +
    (4 * Real.pi / 3) * Δp * r ^ 3 +
    κG * (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ)))

/-- The energy reduces to a cubic in the radius and the Gaussian integral is radius-independent. -/
theorem helfrich_sphere_radial_energy_eq (κ κG c₀ σ Δp : ℝ) {r : ℝ} (hr : 0 < r) :
    helfrichSphereRadialEnergy κ κG c₀ σ Δp r =
      (2 * Real.pi * κ) * (2 - c₀ * r) ^ 2 + (4 * Real.pi * σ) * r ^ 2 +
      (4 * Real.pi * Δp / 3) * r ^ 3 + 4 * Real.pi * κG := by
  sorry

/-- The first derivative along the family of round spheres. -/
theorem helfrich_sphere_radial_hasDerivAt (κ κG c₀ σ Δp : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (helfrichSphereRadialEnergy κ κG c₀ σ Δp)
      (4 * Real.pi * (Δp * r ^ 2 + 2 * σ * r - κ * c₀ * (2 - c₀ * r))) r := by
  sorry

/-- At positive radius, radial stationarity is equivalent to spherical pressure balance. -/
theorem helfrich_sphere_radial_stationary_iff (κ κG c₀ σ Δp : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (helfrichSphereRadialEnergy κ κG c₀ σ Δp) r = 0 ↔
      Δp * r ^ 2 + 2 * σ * r - κ * c₀ * (2 - c₀ * r) = 0 := by
  sorry

end Coelestis.SoftMatter
