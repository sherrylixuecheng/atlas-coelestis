import Coelestis.Elasticity.EshelbyEllipsoidCoulombContinuity
import Coelestis.Elasticity.EshelbyEllipsoidEuclideanPoisson
import Coelestis.Elasticity.EshelbyEllipsoidFarField
import LiebThirring.Analysis.FundamentalSolution
import LiebThirring.Analysis.WeakHarmonic
import LiebThirring.Electrostatics.FaceMeasureDecay

/-!
# EA-14 · Newtonian volume representation of the confocal potential

For positive semiaxes, the scalar confocal potential equals the Newtonian
volume potential of the closed ellipsoid, normalized by `1 / (4π)`.
Both potentials are continuous, decay at infinity, and pair identically
with Laplacians of smooth compactly supported tests, so their difference
vanishes by weak harmonic uniqueness. This is the scalar potential
identity of Di Fratta (2016), Theorem 2.1. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter InnerProductSpace Laplacian LiebThirring MeasureTheory Set WithLp
open scoped ENNReal Topology

namespace Coelestis.Elasticity

private theorem confocal_potential_tendsto_zero (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun x : Position => eshelbyEllipsoidConfocalPotential a (ofLp x))
      (cocompact Position) (𝓝 0) := by
  let e : Position ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have he : Tendsto (fun x : Position => ofLp x) (cocompact Position) (cocompact (Fin 3 → ℝ)) :=
    e.toHomeomorph.map_cocompact.le
  have hFar := (eshelby_ellipsoid_confocal_far_coefficient a ha).comp he
  have hRadius (x : Position) : Real.sqrt (∑ i, ofLp x i ^ 2) = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [Function.comp_def, hRadius] at hFar
  have hNorm : Tendsto (fun x : Position => ‖x‖) (cocompact Position) atTop :=
    tendsto_norm_cocompact_atTop
  have hRatio : Tendsto (fun x : Position =>
      ‖x‖ * eshelbyEllipsoidConfocalPotential a (ofLp x) / ‖x‖)
      (cocompact Position) (𝓝 0) := hFar.div_atTop hNorm
  apply hRatio.congr'
  filter_upwards [hNorm.eventually_gt_atTop 0] with x hx
  exact mul_div_cancel_left₀ _ hx.ne'

private theorem coulomb_volume_tendsto_zero {Ω : Set Position} (hΩ : IsCompact Ω) :
    Tendsto (fun x => (coulombPotential (volume.restrict Ω) x).toReal)
      (cocompact Position) (𝓝 0) := by
  let β := volume.restrict Ω
  have : IsFiniteMeasure β := isFiniteMeasure_restrict.mpr hΩ.measure_ne_top
  obtain ⟨R, hR⟩ := hΩ.isBounded.exists_norm_le
  have hNorm : Tendsto (fun x : Position => ‖x‖) (cocompact Position) atTop :=
    tendsto_norm_cocompact_atTop
  have hDen : Tendsto (fun x : Position => ‖x‖ - R) (cocompact Position) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) hNorm
  have hMajor : Tendsto (fun x : Position => β.real univ / (‖x‖ - R)) (cocompact Position) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDen
  change Tendsto (fun x => (coulombPotential β x).toReal) (cocompact Position) (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hDen.eventually_gt_atTop 0] with x hx
  have hBound : coulombPotential β x ≤ ENNReal.ofReal (1 / (‖x‖ - R)) * β univ := by
    unfold coulombPotential
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with y hy
    exact coulombKernel_le_of_le_norm_sub x y hx
      ((sub_le_sub_left (hR y hy) ‖x‖).trans (norm_sub_norm_le x y))
  have hFinite : ENNReal.ofReal (1 / (‖x‖ - R)) * β univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top β univ)
  calc
    (coulombPotential β x).toReal ≤ (ENNReal.ofReal (1 / (‖x‖ - R)) * β univ).toReal :=
      ENNReal.toReal_mono hFinite hBound
    _ = β.real univ / (‖x‖ - R) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_one hx.le), measureReal_def]
      ring

/-- The normalized confocal expression is the inverse-distance volume integral at every point. -/
theorem eshelby_ellipsoid_confocal_eq_newtonian_volume (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (x : Position) :
    eshelbyEllipsoidConfocalPotential a (ofLp x) =
      (4 * Real.pi)⁻¹ * ∫ y in eshelbyEllipsoidRegion a, ‖x - y‖⁻¹ := by
  let Ω := eshelbyEllipsoidRegion a
  let β := volume.restrict Ω
  let U (y : Position) := eshelbyEllipsoidConfocalPotential a (ofLp y)
  let V (y : Position) := (4 * Real.pi)⁻¹ * (coulombPotential β y).toReal
  have hCompact : IsCompact Ω := isCompact_eshelby_ellipsoid_region a ha
  have : IsFiniteMeasure β := isFiniteMeasure_restrict.mpr hCompact.measure_ne_top
  obtain ⟨hPot, C, hC, hBound⟩ := eshelby_ellipsoid_coulomb_volume_regular a ha
  have hU : Continuous U := by
    have hCartesian : Continuous (eshelbyEllipsoidConfocalPotential a) :=
      continuous_iff_continuousAt.mpr fun y =>
        (eshelby_ellipsoid_confocal_hasFDerivAt a y ha).continuousAt
    exact hCartesian.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))
  have hV : Continuous V := continuous_const.mul hPot
  have hVInfinity : Tendsto V (cocompact Position) (𝓝 0) := by
    simpa only [V, mul_zero] using (coulomb_volume_tendsto_zero hCompact).const_mul ((4 * Real.pi)⁻¹)
  have hUInfinity : Tendsto U (cocompact Position) (𝓝 0) := confocal_potential_tendsto_zero a ha
  have hZero : (fun y => U y - V y) = 0 := by
    apply weak_harmonic_eq_zero (hU.sub hV) ?_
      (by simpa only [Pi.sub_def, sub_zero] using hUInfinity.sub hVInfinity)
    intro φ hφ hφc
    have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hLap := continuous_laplacian_position hφ₂
    have hLapc := hasCompactSupport_laplacian_position hφc
    have hUInt : Integrable (fun y => U y * Δ φ y) :=
      (hU.mul hLap).integrable_of_hasCompactSupport (hLapc.mul_left (f := U))
    have hVInt : Integrable (fun y => V y * Δ φ y) :=
      (hV.mul hLap).integrable_of_hasCompactSupport (hLapc.mul_left (f := V))
    have hUPair : (∫ y, U y * Δ φ y) = -(∫ y, φ y ∂β) :=
      eshelby_ellipsoid_confocal_weak_poisson_euclidean a ha φ hφ₂ hφc
    have hVPair : (∫ y, V y * Δ φ y) = -(∫ y, φ y ∂β) := by
      simp only [V, mul_assoc, integral_const_mul]
      rw [integral_coulombPotential_toReal_mul_laplacian β hC hBound hφ₂ hφc]
      field_simp [Real.pi_ne_zero]
    change (∫ y, (U y - V y) * Δ φ y) = 0
    simp_rw [sub_mul]
    rw [integral_sub hUInt hVInt, hUPair, hVPair, sub_self]
  have hx : U x - V x = 0 := congrFun hZero x
  have hEq := sub_eq_zero.mp hx
  unfold V at hEq
  rw [coulombPotential_toReal_eq_integral β x (ne_top_of_le_ne_top hC (hBound x))] at hEq
  exact hEq

end Coelestis.Elasticity
