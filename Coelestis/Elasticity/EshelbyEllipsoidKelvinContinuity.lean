import Coelestis.Elasticity.EshelbyEllipsoidDensityMoments
import Coelestis.Elasticity.EshelbyKelvinScalarKernelIntegrability
import Coelestis.Elasticity.EshelbyCenteredBallDerivativeExchange

/-!
# EA-14 · Continuity of the Kelvin volume displacement across the ellipsoid interface

Translate the ellipsoid indicator and fix the possibly singular integration
kernel. The translated indicators converge pointwise away from the null
interface and are supported in a common compact set locally. The required
integrability for the physical Kelvin displacement follows from its
Newtonian first and radius third derivative kernels. See Kelvin
(DOI 10.1017/CBO9780511996009.038) and Eshelby (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

set_option maxHeartbeats 700000 in
/-- A translated locally integrable kernel has continuous volume average over the ellipsoid. -/
theorem eshelby_ellipsoid_translated_volume_continuous (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (f : Position → ℝ) (hf : LocallyIntegrable (fun z : Position => f (0 - z))) :
    Continuous (fun x : Position => ∫ y in eshelbyEllipsoidRegion a, f (x - y)) := by
  let Ω := eshelbyEllipsoidRegion a
  let g : Position → ℝ := fun z => f (0 - z)
  let F (x z : Position) := Ω.indicator (fun _ => g z) (z + x)
  have hΩ := isCompact_eshelby_ellipsoid_region a ha
  have hM (y : Position) : y ∈ Ω ↔ 0 ≤ eshelbyEllipsoidDeficit a y := by
    change eshelbyConfocalLevel a (ofLp y) 0 ≤ 1 ↔ 0 ≤ 1 - eshelbyConfocalLevel a (ofLp y) 0
    exact sub_nonneg.symm
  have hDef : Continuous (eshelbyEllipsoidDeficit a) := by
    unfold eshelbyEllipsoidDeficit eshelbyConfocalDeficit eshelbyConfocalLevel
    have hc (i : Fin 3) : Continuous (fun y : Position => ofLp y i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    have hTerm (i : Fin 3) : Continuous (fun y : Position => ofLp y i ^ 2 / (a i ^ 2 + 0)) :=
      ((hc i).pow 2).div_const _
    exact continuous_const.sub (continuous_finsetSum Finset.univ fun i _ => hTerm i)
  have hBoundary : ∀ᵐ y ∂(volume : Measure Position), eshelbyEllipsoidDeficit a y ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using eshelby_ellipsoid_interface_measure_zero a ha
  have hI (x : Position) : (∫ y in Ω, f (x - y)) = ∫ z, F x z := by
    rw [← integral_indicator hΩ.measurableSet]
    rw [← integral_add_right_eq_self x (f := Ω.indicator (fun y => f (x - y)))]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change Ω.indicator (fun y => f (x - y)) (z + x) = Ω.indicator (fun _ => f (0 - z)) (z + x)
    by_cases hz : z + x ∈ Ω <;> simp [hz, show x - (z + x) = 0 - z by abel]
  have hAll : (fun x : Position => ∫ y in eshelbyEllipsoidRegion a, f (x - y)) =
      fun x : Position => ∫ z, F x z := funext hI
  rw [hAll]
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : Position)
  let B := closedBall (0 : Position) (R + (‖x‖ + 1))
  have hBd : Integrable (B.indicator (fun z => ‖g z‖)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hf.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hFMeas (y : Position) : AEStronglyMeasurable (F y) (volume : Measure Position) := by
    have hEq : F y = Set.indicator ((fun z : Position => z + y) ⁻¹' Ω) g := by
      funext z
      by_cases hz : z + y ∈ Ω <;> simp [F, hz]
    rw [hEq]
    exact hf.aestronglyMeasurable.indicator (hΩ.measurableSet.preimage (continuous_id.add continuous_const).measurable)
  refine tendsto_integral_filter_of_dominated_convergence (B.indicator (fun z => ‖g z‖))
    (Eventually.of_forall hFMeas) ?_ hBd ?_
  · have hNear : ball x 1 ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    filter_upwards [hNear] with y hy
    have hy' : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z + y ∈ Ω
    · have hz1 : ‖z + y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
      have hz2 : ‖y‖ ≤ ‖x‖ + 1 := calc
        ‖y‖ = ‖x + (y - x)‖ := by rw [show x + (y - x) = y by abel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := add_le_add le_rfl hy'.le
      have hzB : z ∈ B := by
        rw [mem_closedBall, dist_zero_right]
        calc
          ‖z‖ = ‖(z + y) - y‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖z + y‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add hz1 hz2
      simp [F, hz, hzB]
    · simp only [F, indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  · have hShift := (measurePreserving_add_right (volume : Measure Position) x).quasiMeasurePreserving.ae hBoundary
    filter_upwards [hShift] with z hz
    have hC : Continuous (fun y : Position => eshelbyEllipsoidDeficit a (z + y)) :=
      hDef.comp (continuous_const.add continuous_id)
    have hL : (fun y => F y z) =ᶠ[𝓝 x] fun _ => F x z := by
      rcases lt_or_gt_of_ne hz with hNeg | hPos
      · have hN : ∀ᶠ y in 𝓝 x, eshelbyEllipsoidDeficit a (z + y) < 0 :=
          hC.continuousAt.eventually_lt continuousAt_const hNeg
        filter_upwards [hN] with y hy
        have hY : z + y ∉ Ω := fun h => hy.not_ge ((hM _).mp h)
        have hX : z + x ∉ Ω := fun h => hNeg.not_ge ((hM _).mp h)
        simp only [F, indicator_of_notMem hY, indicator_of_notMem hX]
      · have hP : ∀ᶠ y in 𝓝 x, 0 < eshelbyEllipsoidDeficit a (z + y) :=
          continuousAt_const.eventually_lt hC.continuousAt hPos
        filter_upwards [hP] with y hy
        simp [F, (hM _).mpr hy.le, (hM _).mpr hPos.le]
    exact tendsto_const_nhds.congr' hL.symm

private theorem radius_second_eqOn (i j : Fin 3) :
    EqOn (kelvinPartial (kelvinPartial eshelbyKelvinRadiusKernel i) j)
      (eshelbyKelvinRadiusSecond i j) ({0}ᶜ : Set (Fin 3 → ℝ)) := by
  obtain ⟨_, _, _, _, _, _, hD⟩ := eshelby_kelvin_radius_third_data i j j
  have hFirst : EqOn (kelvinPartial eshelbyKelvinRadiusKernel i) (eshelbyKelvinRadiusFirst i)
      ({0}ᶜ : Set (Fin 3 → ℝ)) := fun z hz => (hD z hz).1.deriv
  intro z hz
  exact (eshelby_partial_eqOn (isClosed_singleton.isOpen_compl) hFirst j hz).trans
    (hD z hz).2.1.deriv

private theorem kernel_derivative_value (lam μ : ℝ) (i j k : Fin 3)
    (z : (Fin 3 → ℝ)) (hz : z ≠ 0) :
    kelvinPartial (eshelbyKelvinScalarKernels lam μ i j) k z =
      μ⁻¹ * ((Pi.single j (1 : ℝ) : (Fin 3 → ℝ)) i) * eshelbyKelvinNewtonFirst k z +
        ((lam + μ) / (μ * (lam + 2 * μ))) * eshelbyKelvinRadiusThird i j k z := by
  obtain ⟨_, _, _, _, hN⟩ := eshelby_kelvin_newton_first_data k
  obtain ⟨_, _, _, _, _, _, hR⟩ := eshelby_kelvin_radius_third_data i j k
  have hY : Continuous (kelvinTranslate z k) := by
    apply continuous_pi
    intro l
    change Continuous (fun t : ℝ => z l + t * if l = k then 1 else 0)
    fun_prop
  have hY0 : kelvinTranslate z k 0 = z := by funext l; simp [kelvinTranslate]
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, kelvinTranslate z k t ∈ ({0}ᶜ : Set (Fin 3 → ℝ)) :=
    hY.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds (hY0.symm ▸ hz))
  have hR' := ((hR z hz).2.2).congr_of_eventuallyEq
    (hNear.mono fun _ ht => radius_second_eqOn i j ht)
  exact (((hN z hz).const_mul _).add (hR'.const_mul _)).deriv


/-- The actual Kelvin dipole volume displacement is continuous on all of space, including the interface. -/
theorem eshelby_ellipsoid_kelvin_volume_continuous (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    Continuous (eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E) := by
  apply continuous_pi
  intro i
  let Ω := eshelbyEllipsoidRegion a
  let c := (lam + μ) / (μ * (lam + 2 * μ))
  let b (j : Fin 3) := μ⁻¹ * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i)
  let f (j k : Fin 3) (z : Position) :=
    eshelbyIsotropicEigenstress lam μ E j k * (b j * eshelbyKelvinNewtonFirst k (ofLp z) +
      c * eshelbyKelvinRadiusThird i j k (ofLp z))
  let W (z : Position) := ∑ j, ∑ k, f j k z
  have hF (j k : Fin 3) : LocallyIntegrable (fun z : Position => f j k (0 - z)) := by
    have hN := (eshelby_kelvin_odd_scalar_jets_locallyIntegrable (0 : Position) k j k).1
    have hR := (eshelby_kelvin_odd_scalar_jets_locallyIntegrable (0 : Position) i j k).2
    have hN' := hN.smul (b j)
    have hR' := hR.smul c
    exact (hN'.add hR').smul (eshelbyIsotropicEigenstress lam μ E j k)
  have hSum (j : Fin 3) : LocallyIntegrable (fun z : Position => ∑ k, f j k (0 - z)) := by
    simp only [Fin.sum_univ_three]
    exact ((hF j 0).add (hF j 1)).add (hF j 2)
  have hW : LocallyIntegrable (fun z : Position => W (0 - z)) := by
    have hEq : (fun z : Position => W (0 - z)) = fun z =>
        (∑ k, f 0 k (0 - z)) + (∑ k, f 1 k (0 - z)) + (∑ k, f 2 k (0 - z)) := by
      funext z
      unfold W
      exact Fin.sum_univ_three _
    rw [hEq]
    exact ((hSum 0).add (hSum 1)).add (hSum 2)
  have hEq (x : Position) :
      eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E x i =
        -(∫ y in Ω, W (x - y)) := by
    rw [eshelby_ellipsoid_kelvin_volume_kernel_eq a lam μ ν hμ hν hLam hLong E x i]
    congr 1
    apply integral_congr_ae
    filter_upwards [(volume.restrict Ω).ae_ne x] with y hy
    have hz : ofLp (x - y) ≠ 0 := by
      intro hp
      apply hy.symm
      apply sub_eq_zero.mp
      simpa only [toLp_ofLp, toLp_zero] using congrArg (toLp 2) hp
    unfold W f
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [kernel_derivative_value lam μ i j k _ hz]
  simp_rw [hEq]
  exact (eshelby_ellipsoid_translated_volume_continuous a ha W hW).neg

end Coelestis.Elasticity
