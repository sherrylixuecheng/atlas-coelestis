import Coelestis.Astrophysics.BondiPositiveRadiusRegularity
import Coelestis.Astrophysics.BondiIsothermalFarField

/-!
# AC-16 · Classical isothermal Bondi flow on positive radii

Reconstruct the positive physical fields from the selected critical Mach
profile. For every positive radius the velocity and density are
differentiable. The stationary wind equation then follows from the
existing Bernoulli equality and constant mass flux. The selected
isothermal far-field theorem supplies the ambient density and vanishing
speed. The sonic radius belongs to the domain of differentiability.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- The selected isothermal fields realize the global solution record. The
velocity derivative in the record is the actual derivative at every positive
radius, and the density is differentiable there. -/
theorem bondi_isothermal_classical_global_solution (p : BondiPhysicalParameters) :
    ∃ (S : BondiGlobalSolution p) (m : ℝ → ℝ),
      (∀ x > 0, IsBondiIsothermalMach x (m x)) ∧
      S.ρ = (fun r => bondiDensity p (r / p.sonicRadius) (m (r / p.sonicRadius))) ∧
      S.v = (fun r => bondiVelocity p (r / p.sonicRadius) (m (r / p.sonicRadius))) ∧
      (∀ r > 0, DifferentiableAt ℝ S.ρ r ∧ HasDerivAt S.v (S.vPrime r) r) ∧
      HasDerivAt S.v (-p.c / p.sonicRadius) p.sonicRadius := by
  have hSonic := bondi_sonicRadius_pos p
  have hFields (r : ℝ) (hr : 0 < r) :
      DifferentiableAt ℝ (bondiPhysicalDensity p) r ∧
        DifferentiableAt ℝ (bondiPhysicalVelocity p) r := by
    have hRadius : DifferentiableAt ℝ (fun y : ℝ => y / p.sonicRadius) r :=
      differentiableAt_id.div_const _
    have hx := div_pos hr hSonic
    have hMach := (bondi_isothermal_mach_differentiable bondiMachProfile bondiMachProfile_spec
      (r / p.sonicRadius) hx).comp r hRadius
    have hDen : (r / p.sonicRadius) ^ 2 * bondiMachProfile (r / p.sonicRadius) ≠ 0 :=
      (mul_pos (pow_pos hx 2) (bondiMachProfile_pos _ hx)).ne'
    unfold bondiPhysicalDensity bondiPhysicalVelocity bondiDensity bondiVelocity
    exact ⟨(differentiableAt_const (p.ρinf * Real.exp (3 / 2))).div
      ((hRadius.pow 2).mul hMach) hDen, hMach.const_mul _⟩
  obtain ⟨hFarDensity, hFarVelocity, _⟩ := bondi_isothermal_physical_far_field p
  let S : BondiGlobalSolution p :=
    { ρ := bondiPhysicalDensity p
      v := bondiPhysicalVelocity p
      vPrime := deriv (bondiPhysicalVelocity p)
      positive := fun _ hr => bondiPhysicalFields_positive p hr
      continuity := fun _ hr => bondiPhysicalFields_continuity p hr
      windEquation := fun r hr => bondi_isothermal_wind_equation
        (fun _ hy => bondiPhysicalFields_continuity p hy)
        (fun _ hy => bondiPhysicalFields_bernoulli p hy)
        hr (bondiPhysicalFields_positive p hr).1
        (hFields r hr).1.hasDerivAt (hFields r hr).2.hasDerivAt
      bernoulli := fun _ hr => bondiPhysicalFields_bernoulli p hr
      farFieldDensity := hFarDensity
      farFieldVelocity := hFarVelocity }
  exact ⟨S, bondiMachProfile, bondiMachProfile_spec, rfl, rfl,
    fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.hasDerivAt⟩,
    bondiPhysicalVelocity_sonic_derivative p⟩

end Coelestis.Astrophysics
