import CoelestisStatements.Electromagnetism.FraunhoferDiffraction

/-!
# Uniform paraxial error for the scalar spherical-wave kernel (EL-10 supplement)

At positive axial distance the exact propagation distance differs from its
quadratic paraxial approximation by at most the fourth power of the transverse
displacement divided by eight axial-distance cubes. In the normalized
scalar spherical-wave kernel the amplitude error is also controlled by the
squared displacement divided by twice the squared axial distance.
The pointwise bound is independent of the slowly varying aperture field.
The boundary integral and its obliquity factors are separate.
-/

namespace Coelestis.Electromagnetism

set_option autoImplicit false


/-- Exact error of the quadratic distance approximation, bounded by its
leading fourth-order term for every transverse displacement. -/
theorem paraxial_distance_error (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    let d := Real.sqrt (z ^ 2 + s)
    0 ≤ z + s / (2 * z) - d ∧
      z + s / (2 * z) - d ≤ s ^ 2 / (8 * z ^ 3) := by
  sorry

/-- In the normalized spherical propagation amplitude, replacing the exact
distance in the denominator by the axial distance has a quadratic error. -/
theorem paraxial_amplitude_error (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    0 ≤ 1 - z / Real.sqrt (z ^ 2 + s) ∧
      1 - z / Real.sqrt (z ^ 2 + s) ≤ s / (2 * z ^ 2) := by
  sorry

/-- Complex phase error between the spherical wave and the Fresnel kernel. -/
theorem paraxial_phase_error (k z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    ‖diffractionPhase (k * Real.sqrt (z ^ 2 + s)) -
      diffractionPhase (k * (z + s / (2 * z)))‖ ≤
      |k| * (s ^ 2 / (8 * z ^ 3)) := by
  sorry

end Coelestis.Electromagnetism
