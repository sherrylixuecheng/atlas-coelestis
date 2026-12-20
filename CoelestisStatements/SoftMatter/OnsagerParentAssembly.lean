import CoelestisStatements.SoftMatter.OnsagerSphericalQuadrupoleGain
import CoelestisStatements.SoftMatter.OnsagerParentOrderedPhase
import CoelestisStatements.SoftMatter.OnsagerDiluteGlobalMinimum
import Mathlib
set_option autoImplicit false
namespace Coelestis.SoftMatter
theorem onsager_parent_trial_assembly (L D c s : ℝ) (hUnit : c ^ 2 + s ^ 2 = 1) :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
        (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
          (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi))) =
        Real.pi * L ^ 2 * D / 2 - (Real.pi * L ^ 2 * D / 16) * onsagerTrialQuadrupole c := by
  exact onsager_trial_excluded_volume_at L D c s hUnit

/-- The ordered-phase witness is exposed as a child result. -/
theorem onsager_parent_ordered_phase_witness_alias : _ := by
  exact onsager_parent_ordered_phase_witness

/-- The dilute global minimum child is exposed without a global phase-diagram claim. -/
theorem onsager_dilute_global_minimum_alias : _ := by
  exact onsager_dilute_global_minimum
end Coelestis.SoftMatter
