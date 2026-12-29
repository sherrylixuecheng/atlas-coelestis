import CoelestisStatements.Microstructure.MullinsSekerkaSectoralSphereVelocity

/-!
# MK-12 · Nonautonomous sectoral amplitude along a growing reference sphere

In the one-sided quasistatic problem of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, allow the spherical
reference radius to follow its radial Stefan law. At each time the
linearized amplitude equation uses the physical sectoral velocity
derivative at the instantaneous radius. Both the radius law and the
linearized kinematic relation are explicit hypotheses on an open
interval.

With capillary factor c of the selected mode, division by the radial
growth rate suggests the primitive
`m (c/2 log R + (1-c/2) log(ΔR-2Γ))`. Differentiating the primitive along
the trajectory and using an integrating factor gives the amplitude
without assuming that the initial amplitude is nonzero.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Microstructure

/-- Logarithm of the amplification factor as a function of the current
reference radius, for a positive radius and positive radial driving. -/
noncomputable def mullinsSekerkaRadiusModePrimitive (m : ℕ) (Δ Γ R : ℝ) : ℝ :=
  let c := mullinsSekerkaModeFactor m
  (m : ℝ) * ((c / 2) * Real.log R + (1 - c / 2) * Real.log (Δ * R - 2 * Γ))

/-- Along the radial Stefan trajectory, the linearized kinematic law
integrates to a ratio of amplification factors at the two radii. -/
theorem mullinsSekerka_growing_radius_sectoral_amplitude
    (m : ℕ) (Δ Γ M a b : ℝ) (hm : 0 < m) (R δ : ℝ → ℝ)
    (hR : ∀ t ∈ Ioo a b, 0 < R t)
    (hDrive : ∀ t ∈ Ioo a b, 0 < Δ * R t - 2 * Γ)
    (hRadial : ∀ t ∈ Ioo a b,
      HasDerivAt R (M * mullinsSekerkaBaseGradient Δ Γ (R t)) t)
    (hKinematic : ∀ t ∈ Ioo a b, HasDerivAt δ
      (δ t * deriv (mullinsSekerkaSectoralSphereNormalVelocity m Δ Γ (R t) M 0 0) 0) t)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    δ t = δ t₀ * Real.exp (mullinsSekerkaRadiusModePrimitive m Δ Γ (R t) -
      mullinsSekerkaRadiusModePrimitive m Δ Γ (R t₀)) := by
  sorry

end Coelestis.Microstructure
