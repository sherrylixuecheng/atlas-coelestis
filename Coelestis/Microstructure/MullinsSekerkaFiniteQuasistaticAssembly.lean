import Coelestis.Microstructure.MullinsSekerkaHarmonicExteriorField
import Coelestis.Microstructure.MullinsSekerkaMixedGibbsThomson
import Coelestis.Microstructure.MullinsSekerkaHarmonicInstability

/-!
# MK-12 · Finite one-sided quasistatic first variation

For the one-sided quasistatic exterior problem of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, the same
calibrated exterior field is used in the Laplace equation, the
Gibbs–Thomson condition and the Stefan velocity. A finite family of
harmonic homogeneous shapes determines one radial graph. The field
solves the radial-angular exterior Laplace equation, converges
uniformly to the driving value at infinity, matches Gibbs–Thomson
through first order on the common displaced interface, and gives
the degree-by-degree velocity multiplier in every chart.

The instability threshold refers to the existence of a nonzero
physical eigenmode over all shape sectors of degree at least two,
independently of the finite family chosen in the field calculation.
Growth first occurs at degree two. At the critical radius degree two
has a nonzero marginal mode and all higher degrees decay. The
assembly uses a frozen reference sphere and a one-sided outer flux.
It concerns finite harmonic perturbations and first variation.

The sector representation comes from Apache-2.0
`gleason-theorem-lean`, pinned to upstream commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter SphericalHarmonics
open scoped Topology BigOperators

namespace Coelestis.Microstructure

/-- The calibrated exterior, displaced boundary and one-sided Stefan
velocity satisfy the finite harmonic first-variation problem. -/
theorem mullinsSekerka_finite_quasistatic_first_variation {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (P : ι → Poly3) (Δ Γ R M : ℝ)
    (hm : ∀ i ∈ modes, 0 < m i) (hP : ∀ i ∈ modes, P i ∈ harmonicHomogeneousSubmodule (m i + 1))
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    let U := fun Q => mullinsSekerkaHarmonicExteriorChart modes m Δ Γ R Q P
    let Uₛ := mullinsSekerkaHarmonicExteriorSphere modes m Δ Γ R P
    let H := fun Q x y => ∑ i ∈ modes, mullinsSekerkaMixedFrameHeight Q (P i) x y
    let boundary := fun Q e => U Q e (R + e * H Q 0 0) 0 0 -
      Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * H Q x y)
    let velocity := fun Q => mullinsSekerkaMovingExteriorVelocity R M (H Q) (U Q)
    let E := fun n rate => ∃ u : sectorL2 (n + 1),
      mullinsSekerkaPhysicalSectorEigenmode n Δ Γ R M u rate
    (∀ (Q : Rotation) (e r : ℝ), 0 < r →
      mullinsSekerkaRadialAngularTrace (U Q e) r = 0 ∧ U Q e r 0 0 = Uₛ e r (Q.toSphere northPole)) ∧
    (∀ e : ℝ, Tendsto (Uₛ e) atTop (𝓝 (Δ • (1 : C(S2, ℝ))))) ∧
    (∀ Q : Rotation, boundary Q 0 = 0 ∧ HasDerivAt (boundary Q) 0 0 ∧ HasDerivAt (velocity Q)
      (∑ i ∈ modes, mullinsSekerkaModeGrowth (m i) Δ Γ R M *
        restrictToSphere (P i) (Q.toSphere northPole)) 0) ∧
    ((∃ n > 0, ∃ rate > 0, E n rate) ↔ 14 * Γ / Δ < R) ∧
    ((∃ rate > 0, E 1 rate) ↔ 14 * Γ / Δ < R) ∧
    (R = 14 * Γ / Δ → E 1 0 ∧ ∀ n > 1, ∀ rate, E n rate → rate < 0) := by
  refine ⟨?_, ?_, ?_, mullinsSekerka_physical_harmonic_instability Δ Γ R M hΔ hΓ hR hM⟩
  · intro Q e r hr
    exact ⟨mullinsSekerka_harmonic_exterior_radial_angular modes m Δ Γ R Q P e r hP hr,
      mullinsSekerka_harmonic_exterior_chart_centre modes m Δ Γ R Q P e r⟩
  · intro e
    exact mullinsSekerka_harmonic_exterior_tendsto modes m Δ Γ R P e
  · intro Q
    obtain ⟨hTrace, hTraceDeriv⟩ := mullinsSekerka_mixed_gibbsThomson_first_variation modes m Δ Γ R Q P hm hP hR
    refine ⟨hTrace, hTraceDeriv, ?_⟩
    change HasDerivAt (mullinsSekerkaMixedFrameVelocity modes m Δ Γ R M Q P) _ 0
    apply (mullinsSekerka_mixed_frame_velocity_deriv modes m Δ Γ R M Q P hm hR).congr_deriv
    apply Finset.sum_congr rfl
    intro i hi
    have hNorth : (northPole : E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
      change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _
      ext j
      fin_cases j <;> simp [EuclideanSpace.single]
    change mullinsSekerkaMixedFrameHeight Q (P i) 0 0 * _ =
      _ * MvPolynomial.eval (Q (northPole : E3)).ofLp (P i)
    simp [mullinsSekerkaMixedFrameHeight, hNorth, mul_comm]

end Coelestis.Microstructure
