import CoelestisStatements.Microstructure.MullinsSekerkaHarmonicChartTrace

/-!
# MK-12 · Actual first-order Gibbs–Thomson trace for harmonic mixtures

The joint one-sided quasistatic exterior field for Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, uses the
calibrated kernel of each harmonic homogeneous polynomial in the
finite shape. At the displaced interface all amplitude factors equal
one to zeroth order, and the radial base derivative acts on the sum
height. The chart Hessian trace gives the same degree-dependent
curvature coefficient on the right side of Gibbs–Thomson. Their
difference has derivative zero in every orthonormal chart.

This uses one fixed reference sphere and a finite mixture of degrees
at least two. It verifies first-order boundary matching for the same
kernel construction as the joint velocity theorem. It does not
require an exact finite-amplitude boundary match or an infinite sum.
The harmonic sector definitions are from Apache-2.0
`gleason-theorem-lean` at commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped BigOperators

namespace Coelestis.Microstructure

/-- Gibbs–Thomson residual evaluated on the single displaced interface
of the calibrated finite harmonic mixture. -/
noncomputable def mullinsSekerkaMixedGibbsThomsonResidual {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3) (e : ℝ) : ℝ :=
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  let height := fun x y => ∑ i ∈ modes, H i x y
  let r := R + e * height 0 0
  let base := mullinsSekerkaRadialField Δ Γ R r
  (base + ∑ i ∈ modes, (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base) * H i 0 0) -
    Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * height x y)

/-- The actual finite joint field matches the Gibbs–Thomson condition to
first order at every frame centre. -/
theorem mullinsSekerka_mixed_gibbsThomson_first_variation {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3)
    (hm : ∀ i ∈ modes, 0 < m i) (hP : ∀ i ∈ modes, P i ∈ harmonicHomogeneousSubmodule (m i + 1))
    (hR : 0 < R) :
    let residual := mullinsSekerkaMixedGibbsThomsonResidual modes m Δ Γ R Q P
    residual 0 = 0 ∧ HasDerivAt residual 0 0 := by
  sorry

end Coelestis.Microstructure
