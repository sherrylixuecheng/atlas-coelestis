import Coelestis.SoftMatter.SphereStrainStokes
import Mathlib.Tactic.LinearCombination

/-!
# PS-17 · The Einstein stresslet integrand from the sphere's boundary traction

**Theory.** Einstein's coefficient `5/2` comes from the stresslet of a rigid no-slip sphere in a
pure straining flow, `S = ∫_{|x| = a} ½ (x ⊗ t + t ⊗ x) dA`, where `t` is the traction exerted
by the fluid. PS-17.5 integrates the shear stresslet with the integrand
`(5/2) η γ a³ sin³θ` written by hand. This module computes that integrand from the PS-33
traction of the exact exterior strain-flow profile, so the integrand is no longer an input.

**Setting.** Sphere of radius `a > 0`, viscosity `η`, pure shear strain `E` with
`E₁₂ = E₂₁ = γ` (`rate`) and all other components zero. On the sphere, `n = (sin θ cos φ,
sin θ sin φ, cos θ)`, `x = a n`, area element `a² sin θ dθ dφ`. Then `(E n)₁ = γ n₂`,
`(E n)₂ = γ n₁` and `n · E n = 2 γ n₁ n₂`. The traction component `t_j` is the PS-33 expression
`η ∂_r u_j(a) − p n_j`, where `u_j` is the radial trace `sphereStrainRay a (E n)_j (n·E n) n_j`
of the exterior profile and `p = −5 η (n·E n)` is the surface pressure (PS-17.3).

**What is derived.**
* `shearStressletIntegrand_eq`: the symmetrized moment `½ (x₁ t₂ + x₂ t₁)` times the area
  element equals `(5/2) η γ a³ sin³θ`, the integrand assumed by PS-17.5. This uses
  `t_j = 5 η (E n)_j` (PS-33.1) and `n₁² + n₂² = sin²θ`.
* `shear_stresslet_of_traction`: the shear stresslet computed from the traction is
  `20 π a³ η γ / 3`.
* `einstein_viscosity_of_traction_moment`: with this stresslet, the dilute independent-sphere
  average `σ₁₂ = 2 η γ + (φ/V) S₁₂` has slope `5η/2` in `φ` at `φ = 0`.

**Explicit model inputs that remain.** The dilute averaging formula
`σ = 2 η E + n S` with number density `n = φ / V` (Batchelor's independent-sphere average) is the
model in which the viscosity is read off; it is not derived from the many-sphere Stokes problem.
The exterior profile is the one of PS-17.1–17.4 (radial reduction); its Cartesian Stokes check
and its uniqueness are not proved here.

**Proof sketch.** Rewrite each traction component with PS-33.1, expand, and use
`sin²φ + cos²φ = 1`; then integrate with PS-33's `sin³` integral and reuse PS-17.5.

**Not covered.** Homogenization of a suspension of many spheres, the `O(φ²)` Batchelor–Green
term, Brownian stresses, and the general (non-shear) components of the stresslet.

Catalogue id: PS-17 (proposed PS-17.6–PS-17.8). Statement and proof written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Traction component on the sphere from the PS-33 data: viscous normal derivative of the
radial trace `sphereStrainRay a w q ni` minus the surface pressure `−5 η q` times `ni`. -/
noncomputable def sphereStrainTractionComponent (a η w q ni : ℝ) : ℝ :=
  η * deriv (sphereStrainRay a w q ni) a - (-5 * η * q) * ni

/-- Shear stresslet integrand for `E₁₂ = E₂₁ = rate`: the symmetrized moment
`½ (x₁ t₂ + x₂ t₁)` with `x = a n`, times the area element `a² sin θ`. Here
`n₁ = sin θ cos φ`, `n₂ = sin θ sin φ`, `(E n)₁ = rate n₂`, `(E n)₂ = rate n₁` and
`n · E n = 2 rate n₁ n₂`. -/
noncomputable def shearStressletIntegrand (a η rate θ φ : ℝ) : ℝ :=
  (a * (Real.sin θ * Real.cos φ) *
      sphereStrainTractionComponent a η (rate * (Real.sin θ * Real.cos φ))
        (2 * rate * (Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ))
        (Real.sin θ * Real.sin φ) +
    a * (Real.sin θ * Real.sin φ) *
      sphereStrainTractionComponent a η (rate * (Real.sin θ * Real.sin φ))
        (2 * rate * (Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ))
        (Real.sin θ * Real.cos φ)) / 2 * (a ^ 2 * Real.sin θ)

/-- **Stresslet integrand from the traction.** The symmetrized traction moment of the exact
strain-flow solution, times the area element, is `(5/2) η rate a³ sin³θ`. -/
theorem shearStressletIntegrand_eq (a η rate θ φ : ℝ) (ha : 0 < a) :
    shearStressletIntegrand a η rate θ φ = (5 / 2 : ℝ) * η * rate * a ^ 3 * Real.sin θ ^ 3 := by
  have hTraction : ∀ w q ni : ℝ, sphereStrainTractionComponent a η w q ni = 5 * η * w :=
    fun w q ni => (sphere_strain_traction a η w q ni ha).2.2
  simp only [shearStressletIntegrand, hTraction]
  linear_combination ((5 / 2 : ℝ) * η * rate * a ^ 3 * Real.sin θ ^ 3) * Real.sin_sq_add_cos_sq φ

/-- **Shear stresslet from the traction.** Integrating the traction moment over the sphere
gives `S₁₂ = 20 π a³ η rate / 3`. -/
theorem shear_stresslet_of_traction (a η rate : ℝ) (ha : 0 < a) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      shearStressletIntegrand a η rate θ φ) = 20 * Real.pi * a ^ 3 * η / 3 * rate := by
  have hPoint : ∀ θ φ : ℝ, shearStressletIntegrand a η rate θ φ =
      (5 / 2 : ℝ) * η * rate * a ^ 3 * Real.sin θ ^ 3 :=
    fun θ φ => shearStressletIntegrand_eq a η rate θ φ ha
  simp only [hPoint]
  exact sphere_strain_shear_stresslet a η rate

/-- **Einstein coefficient from the traction moment.** With the stresslet computed from the
PS-33 traction, the dilute independent-sphere shear stress `2 η rate + (φ / V) S₁₂`, divided by
`2 rate`, has derivative `5η/2` in the volume fraction `φ` at `φ = 0`. -/
theorem einstein_viscosity_of_traction_moment (a η rate : ℝ) (ha : 0 < a) (hRate : rate ≠ 0) :
    let stresslet := ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      shearStressletIntegrand a η rate θ φ
    let volume := 4 * Real.pi * a ^ 3 / 3
    HasDerivAt
      (fun fraction : ℝ => (2 * η * rate + (fraction / volume) * stresslet) / (2 * rate))
      (5 * η / 2) 0 := by
  intro stresslet volume
  have hS : stresslet = 20 * Real.pi * a ^ 3 * η / 3 * rate :=
    shear_stresslet_of_traction a η rate ha
  have hHand := einstein_viscosity_from_sphere_traction a η rate ha hRate
  dsimp only at hHand
  rw [sphere_strain_shear_stresslet] at hHand
  rw [hS]
  exact hHand

end Coelestis.SoftMatter
