import CoelestisStatements.SoftMatter.OnsagerQuadrupoleKernel
import CoelestisStatements.SoftMatter.OnsagerIsotropicKernel
import CoelestisStatements.SoftMatter.OnsagerQuadrupoleTrial
import Mathlib

/-!
# PS-13 · The spherical quadrupole interaction gain

Rotate local polar coordinates so that the test rod is the polar axis.
The cosine relative to the nematic director is c cos θ + s sin θ cos φ,
where c²+s²=1. Azimuthal averaging of P₂ factors into two P₂ values;
combining the result with the polar moment of the slender-rod kernel
gives the exact spherical interaction of the quadrupolar trial.
This computes its interaction gain over isotropy. Phase coexistence and
classification of minimizers remain separate.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- Azimuth average of the quadrupole of a rotated polar direction. -/
theorem onsager_quadrupole_azimuth_average (c s θ : ℝ) (hUnit : c ^ 2 + s ^ 2 = 1) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
      (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi) =
        onsagerTrialQuadrupole c * onsagerTrialQuadrupole (Real.cos θ) := by
  sorry

/-- Axisymmetric trial's excluded-volume convolution evaluated on the test rod. -/
theorem onsager_trial_excluded_volume_at (L D c s : ℝ) (hUnit : c ^ 2 + s ^ 2 = 1) :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
        (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
          (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi))) =
        Real.pi * L ^ 2 * D / 2 - (Real.pi * L ^ 2 * D / 16) * onsagerTrialQuadrupole c := by
  sorry

/-- The ordered trial lowers the mean pair excluded volume by πL²D/80. -/
theorem onsager_trial_pair_excluded_volume (L D : ℝ) :
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x / 2 *
      (∫ θ in (0 : ℝ)..Real.pi,
        (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
          (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
            (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi)))) =
      Real.pi * L ^ 2 * D / 2 - Real.pi * L ^ 2 * D / 80 := by
  sorry

end Coelestis.SoftMatter
