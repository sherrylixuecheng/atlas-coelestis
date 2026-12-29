import CoelestisStatements.Electromagnetism.LienardRadiatedFlux
import CoelestisStatements.Electromagnetism.DipoleRadiation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Leading dipole radiation from two retarded point-charge fields (EL-12)

The observation direction is measured from a fixed center, and the reception event
at radius `R` is `(R n, s + R/c)`. Each source has its own plane-wave limit of the
retarded time. The far fields of the opposite charges are added before taking
the radial Poynting flux. The period average integrates that far-field limit
over solid angle and center time before taking the small-displacement limit.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped InnerProductSpace NNReal Topology

namespace Coelestis.Electromagnetism

/-- The arrival time after subtracting the common radial flight time in direction `n`. -/
noncomputable def dipolePlaneArrival (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (c u : ℝ) : ℝ :=
  u - ⟪n, z u⟫_ℝ / c

/-- The limiting emission time for an observer sent to infinity along a ray. -/
noncomputable def dipoleFarRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (c s : ℝ) : ℝ :=
  Function.invFun (dipolePlaneArrival z n c) s

/-- The coefficient of the received inverse-distance field at fixed center time. -/
noncomputable def dipoleFarAmplitude (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (q ε₀ c s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let u := dipoleFarRetardedTime z n c s
  lienardRadiationAmplitude q ε₀ c n (deriv z u) (deriv (deriv z) u)

/-- One member of the harmonic pair. The other has the negative amplitude. -/
noncomputable def dipoleHarmonicSource (d : EuclideanSpace ℝ (Fin 3)) (ω ε : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  dipoleDisplacement (ε • d) ω

/-- The coherent electric field amplitude of the two opposite charges. -/
noncomputable def dipolePairFarAmplitude (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  dipoleFarAmplitude (dipoleHarmonicSource d ω ε) n q ε₀ c s +
    dipoleFarAmplitude (dipoleHarmonicSource d ω (-ε)) n (-q) ε₀ c s

/-- Radial radiation power per solid angle and per unit time at the detector. -/
noncomputable def dipolePairAngularFlux (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : ℝ :=
  ε₀ * c * ‖dipolePairFarAmplitude d n q ε₀ c ω ε s‖ ^ 2

/-- The coefficient of the displacement amplitude in the harmonic acceleration. -/
noncomputable def dipoleHarmonicAcceleration (d : EuclideanSpace ℝ (Fin 3)) (ω s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (-(ω ^ 2) * Real.cos (ω * s)) • d

/-- The coherent far field with its common factor `ε` removed analytically, so it
extends through `ε = 0`. Each term still uses its own limiting retarded time. -/
noncomputable def dipoleNormalizedAmplitude (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let zp := dipoleHarmonicSource d ω ε
  let zm := dipoleHarmonicSource d ω (-ε)
  let up := dipoleFarRetardedTime zp n c s
  let um := dipoleFarRetardedTime zm n c s
  lienardRadiationAmplitude q ε₀ c n (deriv zp up) (dipoleHarmonicAcceleration d ω up) +
    lienardRadiationAmplitude q ε₀ c n (deriv zm um) (dipoleHarmonicAcceleration d ω um)

/-- The coefficient of `ε²` in the coherent far-field flux. -/
noncomputable def dipoleNormalizedFlux (d n : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε s : ℝ) : ℝ :=
  ε₀ * c * ‖dipoleNormalizedAmplitude d n q ε₀ c ω ε s‖ ^ 2

/-- Solid-angle integral of the received far-field flux over one center-time
period, divided by the length of the period. -/
noncomputable def dipolePairAveragePower (d : EuclideanSpace ℝ (Fin 3))
    (q ε₀ c ω ε : ℝ) : ℝ :=
  ω / (2 * Real.pi) * ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
    dipolePairAngularFlux d p.1.val q ε₀ c ω ε p.2
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi / ω))))

/-- Uniform rationalization of the distance correction at a fixed-center observer. -/
theorem dipole_centered_distance_error
    (n w : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    {M R : ℝ} (hw : ‖w‖ ≤ M) (hR : M < R) :
    0 ≤ ‖R • n - w‖ - R + ⟪n, w⟫_ℝ ∧
      ‖R • n - w‖ - R + ⟪n, w⟫_ℝ ≤ M ^ 2 / (2 * (R - M)) := by
  sorry

/-- For a uniformly subluminal source, the limiting plane arrival equation has a
unique emission time. Bounded displacement controls its shift and the convergence
of the actual retarded time uniformly in direction and center time. -/
theorem dipole_centered_retarded_time
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) {c M : ℝ} {k : ℝ≥0} (s : ℝ)
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hBound : ∀ u : ℝ, ‖z u‖ ≤ M) :
    let u := dipoleFarRetardedTime z n c s
    dipolePlaneArrival z n c u = s ∧
      (∀ r : ℝ, dipolePlaneArrival z n c r = s → r = u) ∧
      |u - s| ≤ M / c ∧
      (∀ R > M, |lwRetardedTime z (R • n) c (s + R / c) - u| ≤
        M ^ 2 / (2 * (R - M) * (c - (k : ℝ)))) ∧
      Tendsto (fun R : ℝ => lwRetardedTime z (R • n) c (s + R / c)) atTop (𝓝 u) := by
  sorry

/-- The actual fields on a fixed-center observation ray, scaled by radius, tend to
the acceleration amplitude evaluated at this source's limiting retarded time. -/
theorem dipole_centered_far_fields
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) {c ε₀ M : ℝ} {k : ℝ≥0} (q s : ℝ)
    (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hSmooth : ContDiff ℝ 2 z)
    (hBound : ∀ u : ℝ, ‖z u‖ ≤ M) :
    let amp := dipoleFarAmplitude z n q ε₀ c s
    Tendsto (fun R : ℝ => R • lwElectricField z (R • n) c ε₀ q (s + R / c))
      atTop (𝓝 amp) ∧
    Tendsto (fun R : ℝ => R • lwMagneticField z (R • n) c ε₀ q (s + R / c))
      atTop (𝓝 (c⁻¹ • lwCross n amp)) := by
  sorry

/-- The actual opposite-charge fields are added before forming the Poynting vector. -/
theorem dipole_pair_far_flux
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q ε s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω)
    (hSpeed : |ε| * ‖d‖ * ω < c) :
    let zp := dipoleHarmonicSource d ω ε
    let zm := dipoleHarmonicSource d ω (-ε)
    Tendsto (fun R : ℝ =>
      let E := lwElectricField zp (R • n) c ε₀ q (s + R / c) +
        lwElectricField zm (R • n) c ε₀ (-q) (s + R / c)
      let B := lwMagneticField zp (R • n) c ε₀ q (s + R / c) +
        lwMagneticField zm (R • n) c ε₀ (-q) (s + R / c)
      R ^ 2 * ⟪poyntingVector ε₀ c E B, n⟫_ℝ) atTop
      (𝓝 (dipolePairAngularFlux d n q ε₀ c ω ε s)) := by
  sorry

/-- Exact factorization, including zero amplitude. The signs of charge and
acceleration both reverse in the second summand, so the leading fields add. -/
theorem dipole_pair_flux_factorization
    (d n : EuclideanSpace ℝ (Fin 3)) (q ε₀ c ω ε s : ℝ) :
    dipolePairAngularFlux d n q ε₀ c ω ε s =
      ε ^ 2 * dipoleNormalizedFlux d n q ε₀ c ω ε s := by
  sorry

/-- The small-displacement angular limit at fixed center time. The equivalent
electric dipole has moment coefficient `q • (2 • d)`. -/
theorem dipole_pair_normalized_angular_limit
    (d n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (q s : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => dipoleNormalizedFlux d n q ε₀ c ω ε s)
      (𝓝 0) (𝓝 (dipoleFlux q ε₀ c 1 n (2 • d) ω s)) := by
  sorry

/-- The leading period-averaged power of the pair of actual harmonic point
charges, expressed through the dipole moment coefficient `2 q d`. -/
theorem dipole_pair_average_power_limit (d : EuclideanSpace ℝ (Fin 3)) (q : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => dipolePairAveragePower d q ε₀ c ω ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (‖q • ((2 : ℝ) • d)‖ ^ 2 * ω ^ 4 / (12 * Real.pi * ε₀ * c ^ 3))) := by
  sorry

/-- For excursions `±ε A cos(ωs) e` along a unit axis, the leading mean power
is the harmonic dipole coefficient for moment amplitude `2 q ε A`. -/
theorem dipole_pair_average_axial_limit
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (q A : ℝ)
    {ε₀ c ω : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ => dipolePairAveragePower (A • e) q ε₀ c ω ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (q ^ 2 * A ^ 2 * ω ^ 4 / (3 * Real.pi * ε₀ * c ^ 3))) := by
  sorry

end Coelestis.Electromagnetism
