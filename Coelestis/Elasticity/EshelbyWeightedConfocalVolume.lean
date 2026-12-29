import Coelestis.Elasticity.EshelbyEllipsoidVolumePotential
import Coelestis.Elasticity.EshelbyWeightedConfocalWeakPoisson

/-!
# EA-14 · Newtonian volume representation of weighted confocal potentials

For positive semiaxes and a positive integer density power, the normalized
weighted confocal expression is the Newtonian potential of the corresponding
power of the ellipsoidal deficit. The weighted measure is dominated by the
homogeneous ellipsoid measure, giving the required Coulomb bounds. The
potentials are continuous, vanish at infinity, and satisfy the same weak
Poisson equation, so weak harmonic uniqueness gives equality. See Bollimpalli
(2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter InnerProductSpace Laplacian LiebThirring MeasureTheory Metric Set WithLp
open scoped ENNReal Topology

namespace Coelestis.Elasticity

set_option maxHeartbeats 600000 in
/-- The weighted confocal expression gives the actual inverse-distance potential of its density. -/
theorem eshelby_weighted_confocal_eq_newtonian_volume (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m) (x : Position) :
    eshelbyWeightedConfocalPotential a (ofLp x) m =
      (4 * Real.pi)⁻¹ * ∫ y, max 0 (eshelbyConfocalDeficit a (ofLp y) 0) ^ m * ‖x - y‖⁻¹ := by
  let Ω := eshelbyEllipsoidRegion a
  let γ : Measure Position := volume.restrict Ω
  let ρ (y : Position) := max 0 (eshelbyConfocalDeficit a (ofLp y) 0) ^ m
  let w (y : Position) := ENNReal.ofReal (ρ y)
  let β : Measure Position := volume.withDensity w
  let U (y : Position) := eshelbyWeightedConfocalPotential a (ofLp y) m
  let V (y : Position) := (4 * Real.pi)⁻¹ * (coulombPotential β y).toReal
  have hρ (y : Position) : 0 ≤ ρ y := pow_nonneg (le_max_left _ _) _
  have hρMeas : Measurable ρ := by
    have hOfLp : Continuous (fun y : Position => ofLp y) := PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)
    have hDeficit : Continuous (fun y : Position => eshelbyConfocalDeficit a (ofLp y) 0) := by
      unfold eshelbyConfocalDeficit eshelbyConfocalLevel
      apply continuous_const.sub
      exact (continuous_finsetSum Finset.univ
        (f := fun (i : Fin 3) (y : Position) => ofLp y i ^ 2 / (a i ^ 2 + 0)) fun i _ =>
        (((continuous_apply i).comp hOfLp).pow 2).div_const (a i ^ 2 + 0))
    exact ((continuous_const.max hDeficit).pow m).measurable
  have hwMeas : Measurable w := hρMeas.ennreal_ofReal
  have hCompact : IsCompact Ω := isCompact_eshelby_ellipsoid_region a ha
  have : IsFiniteMeasure γ := isFiniteMeasure_restrict.mpr hCompact.measure_ne_top
  have hDom : β ≤ γ := by
    rw [show γ = volume.withDensity (Ω.indicator (fun _ => (1 : ℝ≥0∞))) from
      (withDensity_indicator_one hCompact.isClosed.measurableSet).symm]
    apply withDensity_mono
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      have hDef : eshelbyConfocalDeficit a (ofLp y) 0 ≤ 1 := by
        unfold eshelbyConfocalDeficit eshelbyConfocalLevel
        apply sub_le_self
        exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity)
      change ENNReal.ofReal (ρ y) ≤ 1
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (le_max_left _ _) (max_le zero_le_one hDef))
    · rw [indicator_of_notMem hy]
      have hDef : eshelbyConfocalDeficit a (ofLp y) 0 ≤ 0 := by
        apply sub_nonpos.mpr
        exact (lt_of_not_ge hy).le
      change ENNReal.ofReal (max 0 (eshelbyConfocalDeficit a (ofLp y) 0) ^ m) ≤ 0
      rw [max_eq_left hDef, zero_pow hm.ne', ENNReal.ofReal_zero]
  have : IsFiniteMeasure β := isFiniteMeasure_of_le γ hDom
  have hPair (g : Position → ℝ) : (∫ y, g y ∂β) = ∫ y, ρ y * g y := by
    rw [integral_withDensity_eq_integral_toReal_smul hwMeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change (ENNReal.ofReal (ρ y)).toReal • g y = ρ y * g y
    rw [ENNReal.toReal_ofReal (hρ y), smul_eq_mul]
  obtain ⟨_, C, hC, hBoundγ⟩ := eshelby_ellipsoid_coulomb_volume_regular a ha
  have hMon (y : Position) : coulombPotential β y ≤ coulombPotential γ y :=
    lintegral_mono' hDom le_rfl
  have hBound (y : Position) : coulombPotential β y ≤ C := (hMon y).trans (hBoundγ y)
  let D := 3 * (volume : Measure Position).real (ball 0 1) / 2
  have hD : 0 ≤ D := by unfold D; positivity
  have hLocal (y : Position) (r : ℝ) (hr : 0 < r) :
      (∫⁻ z in ball y r, coulombKernel y z ∂β) ≤ ENNReal.ofReal ((D + C.toReal) * r) := by
    by_cases hs : r ≤ 1
    · have hNear : (∫⁻ z in ball y r, coulombKernel y z ∂β) ≤ ENNReal.ofReal (D * r ^ 2) := by
        refine (lintegral_mono' (Measure.restrict_mono_measure hDom _) le_rfl).trans ?_
        convert eshelby_ellipsoid_coulomb_near_field a y r hr using 2
        unfold D
        ring
      apply hNear.trans (ENNReal.ofReal_le_ofReal _)
      calc
        D * r ^ 2 ≤ D * r :=
          mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_right hr.le hs) hD
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ENNReal.toReal_nonneg) hr.le
    · have hConst : C ≤ ENNReal.ofReal ((D + C.toReal) * r) := by
        refine (ENNReal.ofReal_toReal hC).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          C.toReal ≤ D + C.toReal := le_add_of_nonneg_left hD
          _ ≤ _ := le_mul_of_one_le_right (add_nonneg hD ENNReal.toReal_nonneg) (le_of_not_ge hs)
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans ((hBound y).trans hConst)
  have hV : Continuous V := continuous_const.mul
    (continuous_toReal_coulombPotential_of_local_bound β _ (add_nonneg hD ENNReal.toReal_nonneg) hLocal)
  let e : Position ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have he : Tendsto (fun y : Position => ofLp y) (cocompact Position) (cocompact (Fin 3 → ℝ)) :=
    e.toHomeomorph.map_cocompact.le
  obtain ⟨hUCont, hULim⟩ := eshelby_weighted_confocal_regular a ha m
  have hU : Continuous U := hUCont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))
  have hUInfinity : Tendsto U (cocompact Position) (𝓝 0) := hULim.comp he
  obtain ⟨_, hHomLim⟩ := eshelby_weighted_confocal_regular a ha 0
  have hHom (y : Position) : eshelbyWeightedConfocalPotential a (ofLp y) 0 =
      (4 * Real.pi)⁻¹ * (coulombPotential γ y).toReal := by
    have hEq : eshelbyWeightedConfocalPotential a (ofLp y) 0 =
        eshelbyEllipsoidConfocalPotential a (ofLp y) := by
      unfold eshelbyWeightedConfocalPotential eshelbyFixedWeightedConfocalPotential eshelbyEllipsoidConfocalPotential
      norm_num [eshelbyConfocalDeficit]
    rw [hEq, eshelby_ellipsoid_confocal_eq_newtonian_volume a ha y,
      coulombPotential_toReal_eq_integral γ y (ne_top_of_le_ne_top hC (hBoundγ y))]
  have hVInfinity : Tendsto V (cocompact Position) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hHomLim.comp he) ?_ ?_
    · exact Eventually.of_forall fun y => mul_nonneg (by positivity) ENNReal.toReal_nonneg
    · refine Eventually.of_forall fun y => ?_
      change V y ≤ eshelbyWeightedConfocalPotential a (ofLp y) 0
      rw [hHom y]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (ne_top_of_le_ne_top hC (hBoundγ y)) (hMon y)) (by positivity)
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
    have hUPair : (∫ y, U y * Δ φ y) = -(∫ y, φ y ∂β) := by
      rw [hPair]
      exact eshelby_weighted_confocal_weak_poisson a ha m hm φ hφ₂ hφc
    have hVPair : (∫ y, V y * Δ φ y) = -(∫ y, φ y ∂β) := by
      simp only [V, mul_assoc, integral_const_mul]
      rw [integral_coulombPotential_toReal_mul_laplacian β hC hBound hφ₂ hφc]
      field_simp [Real.pi_ne_zero]
    change (∫ y, (U y - V y) * Δ φ y) = 0
    simp_rw [sub_mul]
    rw [integral_sub hUInt hVInt, hUPair, hVPair, sub_self]
  have hEq := sub_eq_zero.mp (show U x - V x = 0 from congrFun hZero x)
  unfold V at hEq
  rw [coulombPotential_toReal_eq_integral β x (ne_top_of_le_ne_top hC (hBound x)), hPair] at hEq
  exact hEq

end Coelestis.Elasticity
