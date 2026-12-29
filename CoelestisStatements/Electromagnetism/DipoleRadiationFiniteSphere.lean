import CoelestisStatements.Electromagnetism.DipoleRadiationFromRetardedFields
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coherent dipole power through a finite detector sphere (EL-12)

A fixed-center detector sphere of radius `R` is sampled over one time period.
Its surface element is `R² dΩ`, and its electric and magnetic fields are each the
sum of the two actual retarded fields. For fixed subluminal excursion, the mean
flux tends to the far-field angular average. The small-excursion limit is then
taken after the radius limit.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped InnerProductSpace NNReal Topology Matrix

namespace Coelestis.Electromagnetism

/-- Radius-scaled radial flux from the sum of the actual fields at `(R n,s+R/c)`. -/
noncomputable def dipoleDetectorFlux (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε R s : ℝ) : ℝ :=
  let zp := dipoleHarmonicSource d ω ε
  let zm := dipoleHarmonicSource d ω (-ε)
  let E := lwElectricField zp (R • n) c ε₀ q (s + R / c) +
    lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
  let B := lwMagneticField zp (R • n) c ε₀ q (s + R / c) +
    lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
  R ^ 2 * ⟪poyntingVector ε₀ c E B, n⟫_ℝ

/-- The detector-sphere flux through one period divided by its duration. -/
noncomputable def dipoleDetectorAveragePower (d : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε R : ℝ) : ℝ :=
  ω / (2 * Real.pi) * ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
    dipoleDetectorFlux d p.1.val q ε₀ c ω ε R p.2
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi / ω))))

/-- Uniform boundedness on all exterior spheres of sufficiently large radius,
with continuity on each sphere and for all center times. -/
theorem dipole_detector_flux_bound
    (d : EuclideanSpace ℝ (Fin 3)) (q ε : ℝ) {ε₀ c ω : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) (hSpeed : |ε| * ‖d‖ * ω < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, max 1 (2 * (|ε| * ‖d‖)) ≤ R →
        Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
          dipoleDetectorFlux d p.1.val q ε₀ c ω ε R p.2) ∧
        ∀ (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
          ∀ s : ℝ, ‖dipoleDetectorFlux d n q ε₀ c ω ε R s‖ ≤ C := by
  sorry


/-- Outside both trajectories the total detector flux has the harmonic period.
The retarded times of the two charges translate separately by that period. -/
theorem dipole_detector_flux_periodic
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q ε R : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hSpeed : |ε| * ‖d‖ * ω < c) (hExterior : |ε| * ‖d‖ < R) :
    Function.Periodic (fun s => dipoleDetectorFlux d n q ε₀ c ω ε R s) (2 * Real.pi / ω) := by
  sorry

/-- The true finite-radius period integral converges to the coherent far-field
integral for every fixed subluminal excursion. -/
theorem dipole_detector_average_at_infinity
    (d : EuclideanSpace ℝ (Fin 3)) (q ε : ℝ) {ε₀ c ω : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) (hSpeed : |ε| * ‖d‖ * ω < c) :
    Tendsto (fun R : ℝ => dipoleDetectorAveragePower d q ε₀ c ω ε R)
      atTop (𝓝 (dipolePairAveragePower d q ε₀ c ω ε)) := by
  sorry

/-- For harmonic excursions along a unit axis, the radius limits exist for every
sufficiently small excursion and their normalized values converge to the dipole
coefficient. This is a sequential large-radius, small-excursion limit. -/
theorem dipole_detector_sequential_limit
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (q A : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    (∀ᶠ ε : ℝ in 𝓝[≠] 0,
      Tendsto (fun R : ℝ => dipoleDetectorAveragePower (A • e) q ε₀ c ω ε R / ε ^ 2)
        atTop (𝓝 (dipolePairAveragePower (A • e) q ε₀ c ω ε / ε ^ 2))) ∧
    Tendsto (fun ε : ℝ => dipolePairAveragePower (A • e) q ε₀ c ω ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (q ^ 2 * A ^ 2 * ω ^ 4 / (3 * Real.pi * ε₀ * c ^ 3))) := by
  sorry

end Coelestis.Electromagnetism
