import Coelestis.Elasticity.EshelbyEllipsoidVolumePotential
import Coelestis.Elasticity.EshelbyRadiusWeakPoisson
import LiebThirring.Analysis.FundamentalSolutionMeasures

/-!
# EA-14 · Weak Poisson equation of the ellipsoid's radius volume potential

For positive semiaxes, integrate the Euclidean distance to the source point
against volume restricted to the actual closed ellipsoid. With normalization
`−1/(8π)`, its weak Laplacian is minus the confocal Newtonian potential.
The pointwise kernel pairing is integrated over the source region by Fubini.
Eshelby (1957), DOI 10.1098/rspa.1957.0133, is background for the
ellipsoidal elastic inclusion and its potential construction.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open InnerProductSpace Laplacian LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The normalized radius volume potential of the Euclidean ellipsoid. -/
noncomputable def eshelbyEllipsoidBiPotential (a : Fin 3 → ℝ) (x : Position) : ℝ :=
  -(8 * Real.pi)⁻¹ * ∫ y in eshelbyEllipsoidRegion a, ‖x - y‖

private theorem integrable_radius_mul_laplacian_prod {Ω : Set Position} (hΩ : IsCompact Ω)
    {φ : Position → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun p : Position × Position => ‖p.1 - p.2‖ * Δ φ p.1)
      (volume.prod (volume.restrict Ω)) := by
  let β := volume.restrict Ω
  have : IsFiniteMeasure β := isFiniteMeasure_restrict.mpr hΩ.measure_ne_top
  have hLap := continuous_laplacian_position hφ
  have hLapc := hasCompactSupport_laplacian_position hφc
  have hY : Integrable (fun y : Position => ‖y‖) β :=
    continuous_norm.continuousOn.integrableOn_compact hΩ
  have hLapInt : Integrable (fun x : Position => ‖Δ φ x‖) :=
    hLap.norm.integrable_of_hasCompactSupport hLapc.norm
  have hXLapInt : Integrable (fun x : Position => ‖x‖ * ‖Δ φ x‖) :=
    (continuous_norm.mul hLap.norm).integrable_of_hasCompactSupport hLapc.norm.mul_left
  have hMajor : Integrable (fun p : Position × Position =>
      (‖p.1‖ * ‖Δ φ p.1‖) * 1 + ‖Δ φ p.1‖ * ‖p.2‖) (volume.prod β) :=
    (hXLapInt.mul_prod (integrable_const (1 : ℝ))).add (hLapInt.mul_prod hY)
  refine hMajor.mono' (by
    exact (((continuous_fst.sub continuous_snd).norm).mul (hLap.comp continuous_fst)).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_mul, Real.norm_of_nonneg (norm_nonneg (p.1 - p.2))]
  calc
    _ ≤ (‖p.1‖ + ‖p.2‖) * ‖Δ φ p.1‖ := mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by ring

/-- The actual radius volume potential has weak Laplacian minus the Newtonian potential. -/
theorem eshelby_ellipsoid_bipotential_weak_poisson (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (φ : Position → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyEllipsoidBiPotential a x * Δ φ x) =
      -(∫ x, eshelbyEllipsoidConfocalPotential a (ofLp x) * φ x) := by
  let Ω := eshelbyEllipsoidRegion a
  let β := volume.restrict Ω
  let c := -(8 * Real.pi)⁻¹
  let P (x : Position) := (coulombPotential β x).toReal
  let Φ (x : Position) := eshelbyEllipsoidConfocalPotential a (ofLp x)
  have hΩ : IsCompact Ω := isCompact_eshelby_ellipsoid_region a ha
  have : IsFiniteMeasure β := isFiniteMeasure_restrict.mpr hΩ.measure_ne_top
  obtain ⟨_, C, hC, hBound⟩ := eshelby_ellipsoid_coulomb_volume_regular a ha
  have hProd := integrable_radius_mul_laplacian_prod hΩ hφ hφc
  have hInvPair : (∫ x, P x * φ x) = ∫ y, (∫ x, ‖x - y‖⁻¹ * φ x) ∂β :=
    integral_coulombPotential_toReal_mul_eq_integral_integral β hC hBound hφ.continuous hφc
  have hValue (x : Position) : Φ x = (4 * Real.pi)⁻¹ * P x := by
    unfold P
    rw [coulombPotential_toReal_eq_integral β x (ne_top_of_le_ne_top hC (hBound x))]
    exact eshelby_ellipsoid_confocal_eq_newtonian_volume a ha x
  change (∫ x, (c * ∫ y, ‖x - y‖ ∂β) * Δ φ x) = -(∫ x, Φ x * φ x)
  calc
    _ = c * ∫ x, ∫ y, ‖x - y‖ * Δ φ x ∂β := by
      simp_rw [mul_assoc, integral_mul_const, integral_const_mul]
    _ = c * ∫ y, (∫ x, ‖x - y‖ * Δ φ x) ∂β := by
      rw [integral_integral_swap hProd]
    _ = c * ∫ y, (2 * ∫ x, ‖x - y‖⁻¹ * φ x) ∂β := by
      simp_rw [eshelby_radius_weak_poisson _ φ hφ hφc, mul_assoc, integral_const_mul]
    _ = -(∫ x, Φ x * φ x) := by
      simp_rw [hValue, mul_assoc, integral_const_mul]
      rw [← hInvPair]
      unfold c
      field_simp [Real.pi_ne_zero]
      ring

end Coelestis.Elasticity
