import CoelestisStatements.Electromagnetism.DipoleRadiationFiniteSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint large-radius and small-excursion dipole limit (EL-12)

Take the radius to infinity and the nonzero harmonic excursion to zero in the
product filter. The opposite charges' stationary electric terms cancel before
normalization. Their retarded times remain distinct at each observation event.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology Matrix

namespace Coelestis.Electromagnetism

/-- Radius- and excursion-scaled coherent electric field at the actual detector. -/
noncomputable def dipoleNormalizedDetectorElectric (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω R ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (R / ε) • (lwElectricField (dipoleHarmonicSource d ω ε) (R • n) c ε₀ q (s + R / c) +
    lwElectricField (dipoleHarmonicSource d ω (-ε)) (R • n) c ε₀ (-q) (s + R / c))

/-- Radius- and excursion-scaled coherent magnetic field at the actual detector. -/
noncomputable def dipoleNormalizedDetectorMagnetic (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω R ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (R / ε) • (lwMagneticField (dipoleHarmonicSource d ω ε) (R • n) c ε₀ q (s + R / c) +
    lwMagneticField (dipoleHarmonicSource d ω (-ε)) (R • n) c ε₀ (-q) (s + R / c))

/-- Uniform shift of the actual retarded time from the center clock. -/
theorem dipole_detector_harmonic_clock
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (R ε s : ℝ)
    {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) (hR : 0 ≤ R)
    (hSpeed : |ε| * ‖d‖ * ω < c) :
    |lwRetardedTime (dipoleHarmonicSource d ω ε) (R • n) c (s + R / c) - s| ≤
      |ε| * ‖d‖ / c := by
  sorry

/-- Joint limit of the two actual normalized detector fields. -/
theorem dipole_detector_joint_fields
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    let E := larmorField q ε₀ c 1 n (deriv (deriv (dipoleDisplacement ((2 : ℝ) • d) ω)) s)
    Tendsto (fun p : ℝ × ℝ => dipoleNormalizedDetectorElectric d n q ε₀ c ω p.1 p.2 s)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 E) ∧
    Tendsto (fun p : ℝ × ℝ => dipoleNormalizedDetectorMagnetic d n q ε₀ c ω p.1 p.2 s)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 (radiationMagneticField c n E)) := by
  sorry

/-- The averaged normalized coherent power converges jointly in radius and
excursion to the electric dipole coefficient. -/
theorem dipole_detector_average_joint_limit
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (q A : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun p : ℝ × ℝ => dipoleDetectorAveragePower (A • e) q ε₀ c ω p.2 p.1 / p.2 ^ 2)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 (q ^ 2 * A ^ 2 * ω ^ 4 / (3 * Real.pi * ε₀ * c ^ 3))) := by
  sorry

end Coelestis.Electromagnetism
