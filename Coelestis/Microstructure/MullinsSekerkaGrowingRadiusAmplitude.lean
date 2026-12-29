import Coelestis.Microstructure.MullinsSekerkaSectoralSphereVelocity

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
  let c := mullinsSekerkaModeFactor m
  let P (s : ℝ) := mullinsSekerkaRadiusModePrimitive m Δ Γ (R s)
  let σ (s : ℝ) := mullinsSekerkaModeGrowth m Δ Γ (R s) M
  have hPrimitive (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt P (σ s) s := by
    have hRs := (hR s hs).ne'
    have hDs := (hDrive s hs).ne'
    have hRadius := hRadial s hs
    have hDr := (hRadius.const_mul Δ).sub_const (2 * Γ)
    have hLog1 := (hRadius.log hRs).const_mul (c / 2)
    have hLog2 := (hDr.log hDs).const_mul (1 - c / 2)
    have hd := (hLog1.fun_add hLog2).const_mul (m : ℝ)
    apply (show HasDerivAt P _ s from hd).congr_deriv
    change (m : ℝ) * ((c / 2) * (M * mullinsSekerkaBaseGradient Δ Γ (R s) / R s) +
        (1 - c / 2) * ((Δ * (M * mullinsSekerkaBaseGradient Δ Γ (R s))) /
          (Δ * R s - 2 * Γ))) = σ s
    unfold σ
    rw [mullinsSekerkaModeGrowth_factor m Δ Γ (R s) M (hR s hs)]
    unfold mullinsSekerkaBaseGradient
    dsimp only [c]
    field_simp [hRs, hDs]
    ring
  have hδ (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt δ (δ s * σ s) s := by
    have hVel := (mullinsSekerka_sectoral_sphere_normal_velocity_deriv m Δ Γ (R s) M 0 0
      hm (hR s hs) (by norm_num)).deriv
    rw [(mullinsSekerka_sectoral_periodic_normalized m).2, one_mul] at hVel
    simpa only [hVel] using hKinematic s hs
  let Q (s : ℝ) := δ s * Real.exp (-P s)
  have hQ (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt Q 0 s := by
    have hExp := (hPrimitive s hs).neg.exp
    apply ((hδ s hs).fun_mul hExp).congr_deriv
    ring
  have hConst : EqOn Q (fun _ => Q t₀) (Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    · exact fun s hs => (hQ s hs).differentiableAt.differentiableWithinAt
    · exact differentiableOn_const _
    · exact fun s hs => by rw [(hQ s hs).deriv, deriv_const]
    · exact ht₀
    · rfl
  have hValue := hConst ht
  change δ t * Real.exp (-P t) = δ t₀ * Real.exp (-P t₀) at hValue
  change δ t = δ t₀ * Real.exp (P t - P t₀)
  calc
    δ t = δ t * Real.exp (-P t) * Real.exp (P t) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = δ t₀ * Real.exp (-P t₀) * Real.exp (P t) := by rw [hValue]
    _ = δ t₀ * Real.exp (P t - P t₀) := by
      rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg, add_comm (-P t₀) (P t)]

end Coelestis.Microstructure
