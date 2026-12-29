import Coelestis.SoftMatter.HelfrichRoundSphereGaussBonnet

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
  unfold helfrichSphereRadialEnergy
  rw [helfrich_round_curvature_integral r hr.ne']
  field_simp [hr.ne'] <;> ring

/-- The first derivative along the family of round spheres. -/
theorem helfrich_sphere_radial_hasDerivAt (κ κG c₀ σ Δp : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (helfrichSphereRadialEnergy κ κG c₀ σ Δp)
      (4 * Real.pi * (Δp * r ^ 2 + 2 * σ * r - κ * c₀ * (2 - c₀ * r))) r := by
  have hCurvature : HasDerivAt (fun x : ℝ => 2 - c₀ * x) (-c₀) r := by
    simpa using ((hasDerivAt_id' r).const_mul c₀).const_sub 2
  have hBend := (hCurvature.pow 2).const_mul (2 * Real.pi * κ)
  have hArea := (hasDerivAt_pow 2 r).const_mul (4 * Real.pi * σ)
  have hVolume := (hasDerivAt_pow 3 r).const_mul (4 * Real.pi * Δp / 3)
  have hPolynomial := ((hBend.add hArea).add hVolume).add_const (4 * Real.pi * κG)
  have hNear : helfrichSphereRadialEnergy κ κG c₀ σ Δp =ᶠ[𝓝 r]
      (fun x : ℝ => (2 * Real.pi * κ) * (2 - c₀ * x) ^ 2 + (4 * Real.pi * σ) * x ^ 2 +
        (4 * Real.pi * Δp / 3) * x ^ 3 + 4 * Real.pi * κG) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact helfrich_sphere_radial_energy_eq κ κG c₀ σ Δp hx
  exact (hPolynomial.congr_of_eventuallyEq hNear).congr_deriv (by norm_num <;> ring)

/-- At positive radius, radial stationarity is equivalent to spherical pressure balance. -/
theorem helfrich_sphere_radial_stationary_iff (κ κG c₀ σ Δp : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (helfrichSphereRadialEnergy κ κG c₀ σ Δp) r = 0 ↔
      Δp * r ^ 2 + 2 * σ * r - κ * c₀ * (2 - c₀ * r) = 0 := by
  rw [(helfrich_sphere_radial_hasDerivAt κ κG c₀ σ Δp hr).deriv]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · intro h
    rw [h, mul_zero]

end Coelestis.SoftMatter
