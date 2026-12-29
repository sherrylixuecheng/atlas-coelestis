import CoelestisStatements.GeneralRelativity.OppenheimerSnyder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# GR-26 · Central outgoing null characteristics during Oppenheimer–Snyder collapse

For a dust ball with `0 < r_c < 2`, its unit-sphere polar boundary angle is
`χ_b = 2 arctan(r_c/2)`. In conformal development angle η, an admissible ray emitted
at the center has `η_e ≥ 0` and first reaches the boundary at `η_e + χ_b < π`.
The constructed ray has an actual future null tangent in the regular interior FLRW
chart. Its parameter is η.

The surface crosses `R = 2M` at phase `π - 2χ_b`. For admissible collapsing-branch
emissions, arrival is before, at, or after this crossing according to the order of
`η_e` and `π - 3χ_b`. The threshold need not lie in the admissible emission interval.

Catalogue id: GR-26. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set Lightlike Lightlike.Cosmology

namespace Coelestis.GeneralRelativity

/-- Proper FLRW time as a function of the dust development angle. -/
noncomputable def osPhaseProperTime (am η : ℝ) : ℝ := am / 2 * (η + sin η)

/-- Polar location of the comoving boundary in the unit three-sphere. -/
noncomputable def osBoundaryPolarAngle (rc : ℝ) : ℝ := 2 * arctan (rc / 2)

/-- A central outgoing characteristic written directly in the Cartesian interior chart. -/
noncomputable def osOutgoingCenterRay (am ηe η : ℝ) : Fin 4 → ℝ :=
  ![osPhaseProperTime am η, 2 * tan ((η - ηe) / 2), 0, 0]

/-- The exact development phase of the dust surface at its collapsing radius crossing. -/
theorem os_explicit_surface_crossing_phase {am rc : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2) :
    let ηH := π - 2 * osBoundaryPolarAngle rc
    let τH := osPhaseProperTime am ηH
    τH ∈ Ioo 0 (osCollapseTime am) ∧ osRadius am rc τH = 2 * osMass am rc := by
  sorry

/-- A future radial null ray from the center reaches the comoving boundary for the first time
at development angle `η_e + χ_b`. Its actual chart velocity is given explicitly. -/
theorem os_outgoing_center_null_characteristic {am rc ηe : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2)
    (hEmission : 0 ≤ ηe) (hRegular : ηe + osBoundaryPolarAngle rc < π) :
    let ηb := ηe + osBoundaryPolarAngle rc
    let q := osOutgoingCenterRay am ηe
    let v (η : ℝ) : Fin 4 → ℝ := ![osScale am (q η 0), 1 + (q η 1) ^ 2 / 4, 0, 0]
    q ηe = ![osPhaseProperTime am ηe, 0, 0, 0] ∧
    q ηb = ![osPhaseProperTime am ηb, rc, 0, 0] ∧
    (∀ η ∈ Icc ηe ηb,
      q η ∈ flrwDomain (osInterval am) 1 ∧ HasDerivAt q (v η) η ∧
        metricPair (flrwMetric (osScale am) 1) (q η) (v η) (v η) = 0 ∧ 0 < v η 0) ∧
    (∀ η ∈ Ico ηe ηb, 0 ≤ q η 1 ∧ q η 1 < rc) := by
  sorry

/-- For each admissible emission, the surface radius at first arrival is above, equal to,
or below (2M) exactly as the emission phase is below, equal to, or above the threshold.
Only regular interior rays emitted on the collapsing branch are compared. -/
theorem os_center_ray_arrival_crossing_order {am rc ηe : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2)
    (hEmission : 0 ≤ ηe) (hRegular : ηe + osBoundaryPolarAngle rc < π) :
    let ηb := ηe + osBoundaryPolarAngle rc
    let radiusAtArrival := osRadius am rc (osOutgoingCenterRay am ηe ηb 0)
    let threshold := π - 3 * osBoundaryPolarAngle rc
    (2 * osMass am rc < radiusAtArrival ↔ ηe < threshold) ∧
    (radiusAtArrival = 2 * osMass am rc ↔ ηe = threshold) ∧
    (radiusAtArrival < 2 * osMass am rc ↔ threshold < ηe) := by
  sorry

end Coelestis.GeneralRelativity
