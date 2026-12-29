import Coelestis.Plasma.VlasovCoulombFarField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# PL-107 · Whole-space Coulomb charge and field energy by cutoff exhaustion

The actual unnormalized Coulomb potential and field of a signed compactly
supported integrable charge in three dimensions are assumed to be C¹, to
satisfy the negative gradient relation, and to obey Gauss's law with factor
(4π). Smooth dilates give a compactly supported integration by parts.
The PL-97 bounds control the cutoff error and the exterior field energy.
Dominated convergence gives the full-space identity with no neutrality
condition or whole-space integrability hypothesis on the potential–field product.

This fixed-time result assumes the differential Coulomb identities and
does not prove existence of classical fields or time-dependent energy conservation.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped Topology

namespace Coelestis.Plasma

private noncomputable def energyUnitBump : ContDiffBump (0 : VlasovVelocity3) where
  rIn := 5 / 4
  rOut := 7 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def energyCutoff (R : ℝ) (x : VlasovVelocity3) : ℝ :=
  energyUnitBump (R⁻¹ • x)

private theorem energyCutoff_contDiff (R : ℝ) : ContDiff ℝ 1 (energyCutoff R) := by
  have hs : ContDiff ℝ 1 (fun x : VlasovVelocity3 => R⁻¹ • x) :=
    contDiff_id.const_smul R⁻¹
  exact energyUnitBump.contDiff.comp hs

private theorem energyCutoff_one {R : ℝ} (hR : 0 < R) {x : VlasovVelocity3}
    (hx : ‖x‖ ≤ R) : energyCutoff R x = 1 := by
  apply energyUnitBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    ← div_eq_inv_mul]
  change ‖x‖ / R ≤ 5 / 4
  have := (div_le_one hR).mpr hx
  linarith

private theorem energyCutoff_zero {R : ℝ} (hR : 0 < R) {x : VlasovVelocity3}
    (hx : (7 / 4) * R ≤ ‖x‖) : energyCutoff R x = 0 := by
  apply energyUnitBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    ← div_eq_inv_mul]
  exact (le_div_iff₀ hR).mpr hx

private theorem energyCutoff_support {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (energyCutoff R) := by
  apply HasCompactSupport.intro (K := closedBall 0 ((7 / 4) * R)) (isCompact_closedBall _ _)
  intro x hx
  exact energyCutoff_zero hR ((lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le)

private theorem energyCutoff_deriv_zero {R : ℝ} (hR : 0 < R) {x : VlasovVelocity3}
    (hx : ¬ (R < ‖x‖ ∧ ‖x‖ < 2 * R)) : fderiv ℝ (energyCutoff R) x = 0 := by
  change ¬ (R < ‖x‖ ∧ ‖x‖ < 2 * R) at hx
  by_cases hInner : ‖x‖ ≤ R
  · have he : energyCutoff R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      have hx' : ‖R⁻¹ • x‖ < energyUnitBump.rIn := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
        change ‖x‖ / R < 5 / 4
        have := (div_le_one hR).mpr hInner
        linarith
      have hCont : Continuous (fun y : VlasovVelocity3 => ‖R⁻¹ • y‖) := by fun_prop
      filter_upwards [hCont.continuousAt.eventually_lt continuousAt_const hx'] with y hy
      exact energyUnitBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy.le)
    simpa using he.fderiv_eq (𝕜 := ℝ)
  · have hOuter : 2 * R ≤ ‖x‖ := le_of_not_gt (fun h => hx ⟨lt_of_not_ge hInner, h⟩)
    have hx' : (7 / 4) * R < ‖x‖ := by linarith
    have he : energyCutoff R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hx'] with y hy
      exact energyCutoff_zero hR hy.le
    simpa using he.fderiv_eq (𝕜 := ℝ)

private theorem energyCutoff_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 0 < R → ∀ (x : VlasovVelocity3) (i : Fin 3),
      |fderiv ℝ (energyCutoff R) x (EuclideanSpace.single i 1)| ≤ B / R := by
  have hb : HasCompactSupport (energyUnitBump : VlasovVelocity3 → ℝ) := by
    rw [HasCompactSupport, energyUnitBump.tsupport_eq]
    exact isCompact_closedBall _ _
  have hc : Continuous (fun x => ‖fderiv ℝ (energyUnitBump : VlasovVelocity3 → ℝ) x‖) :=
    (energyUnitBump.contDiff (n := 1)).continuous_fderiv (by norm_num) |>.norm
  have hs : HasCompactSupport (fderiv ℝ (energyUnitBump : VlasovVelocity3 → ℝ)) := hb.fderiv ℝ
  obtain ⟨B, hB⟩ := hs.bddAbove_image hc.continuousOn
  have hGlobal (x : VlasovVelocity3) :
      ‖fderiv ℝ (energyUnitBump : VlasovVelocity3 → ℝ) x‖ ≤ max B 0 := by
    by_cases hx : x ∈ tsupport (fderiv ℝ (energyUnitBump : VlasovVelocity3 → ℝ))
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro R hR x i
  change |fderiv ℝ (fun y => energyUnitBump (R⁻¹ • y)) x (EuclideanSpace.single i 1)| ≤ _
  rw [fderiv_comp_smul, smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hn : ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one i
  simpa only [hn, mul_one] using hGlobal (R⁻¹ • x)

private theorem energyCutoff_integral_tendsto (f : VlasovVelocity3 → ℝ) (hf : Integrable f) :
    Tendsto (fun R : ℝ => ∫ x, energyCutoff R x * f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun R => (energyCutoff_contDiff R).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (.of_forall fun R => .of_forall fun x => ?_)
    hf.norm (.of_forall fun x => ?_)
  · change ‖energyUnitBump (R⁻¹ • x) * f x‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (energyUnitBump.nonneg' _)]
    exact mul_le_of_le_one_left (norm_nonneg _) energyUnitBump.le_one
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with R hR
    have hRp : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
    rw [energyCutoff_one hRp ((le_max_right _ _).trans hR), one_mul]

private theorem compactCharge_fieldEnergy_integrable (ρ : VlasovVelocity3 → ℝ) (S : ℝ)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hField : Continuous (vlasovCoulombFieldOfDensity ρ)) :
    Integrable (fun x => ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2) := by
  let R := max 1 (2 * S)
  let M := ∫ y, |ρ y|
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hMeas : MeasurableSet {x : VlasovVelocity3 | R < ‖x‖} :=
    measurableSet_Ioi.preimage continuous_norm.measurable
  have hTail := (vlasov_monopole_exterior_field_energy (4 * M) R hR).1
  have hTail' : IntegrableOn (fun x => ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2)
      {x | R < ‖x‖} := by
    apply hTail.mono' (hField.norm.pow 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) hMeas] with x hx
    have hxR : R < ‖x‖ := hx
    have hxPos := hR.trans hxR
    have hSep : ‖x‖ / 2 ≤ ‖x‖ - S := by
      linarith [le_max_right 1 (2 * S)]
    have hxS : S < ‖x‖ := by linarith
    have hExt := (vlasov_compact_charge_exterior_coulomb ρ S hρ hSupp x hxS).2.2.2
    have hBound : ‖vlasovCoulombFieldOfDensity ρ x‖ ≤ ‖vlasovMonopoleField (4 * M) x‖ := by
      refine hExt.trans ((div_le_div_of_nonneg_left hM (sq_pos_of_pos (half_pos hxPos))
        (pow_le_pow_left₀ (half_pos hxPos).le hSep 2)).trans_eq ?_)
      rw [vlasovMonopoleField, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        vlasov_coulomb_kernel_norm]
      field_simp [hxPos.ne']
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hBound 2
  have hNear : IntegrableOn (fun x => ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2)
      (closedBall 0 R) := (hField.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [← integrableOn_univ, ← show closedBall (0 : VlasovVelocity3) R ∪ {x | R < ‖x‖} =
      univ by ext x; simp [le_or_gt]]
  exact hNear.union hTail'

private theorem compactCharge_potentialDensity_integrable
    (ρ : VlasovVelocity3 → ℝ) (S : ℝ) (hρ : Integrable ρ)
    (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hPotential : Continuous (vlasovCoulombPotentialOfDensity ρ)) :
    Integrable (fun x => vlasovCoulombPotentialOfDensity ρ x * ρ x) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : VlasovVelocity3) S).bddAbove_image
    hPotential.norm.continuousOn
  refine (hρ.norm.const_mul B).mono' (hPotential.aestronglyMeasurable.mul
    hρ.aestronglyMeasurable) ?_
  filter_upwards [hSupp] with x hx
  by_cases hInside : ‖x‖ ≤ S
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hB (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hInside))) (norm_nonneg _)
  · rw [hx (lt_of_not_ge hInside), mul_zero, norm_zero, mul_zero]

/-- For the actual Coulomb fields with classical differential relations,
both energy densities are integrable and their whole-space integrals agree
in the normalization `div E = 4πρ`. -/
theorem vlasov_compact_charge_coulomb_energy
    (ρ : VlasovVelocity3 → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hPotential : ContDiff ℝ 1 (vlasovCoulombPotentialOfDensity ρ))
    (hField : ContDiff ℝ 1 (vlasovCoulombFieldOfDensity ρ))
    (hGradient : ∀ x i, fderiv ℝ (vlasovCoulombPotentialOfDensity ρ) x
      (EuclideanSpace.single i 1) = -vlasovCoulombFieldOfDensity ρ x i)
    (hGauss : ∀ᵐ x ∂volume, (∑ i : Fin 3, fderiv ℝ
      (fun y => vlasovCoulombFieldOfDensity ρ y i) x (EuclideanSpace.single i 1)) =
        (4 * Real.pi) * ρ x) :
    Integrable (fun x => vlasovCoulombPotentialOfDensity ρ x * ρ x) ∧
    Integrable (fun x => ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2) ∧
    (∫ x, ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2) =
      (4 * Real.pi) * ∫ x, vlasovCoulombPotentialOfDensity ρ x * ρ x := by
  let φ := vlasovCoulombPotentialOfDensity ρ
  let E := vlasovCoulombFieldOfDensity ρ
  let e (i : Fin 3) : VlasovVelocity3 := EuclideanSpace.single i 1
  let Ec (i : Fin 3) (x : VlasovVelocity3) := E x i
  let D (R : ℝ) (i : Fin 3) (x : VlasovVelocity3) := fderiv ℝ (energyCutoff R) x (e i)
  let err (R : ℝ) (i : Fin 3) (x : VlasovVelocity3) := D R i x * (φ x * Ec i x)
  let errI (R : ℝ) (i : Fin 3) := ∫ x, err R i x
  have hEc (i : Fin 3) : ContDiff ℝ 1 (Ec i) := by
    change ContDiff ℝ 1 ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ E)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hField
  have hDc (R : ℝ) (i : Fin 3) : Continuous (D R i) :=
    ((energyCutoff_contDiff R).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpInt := compactCharge_potentialDensity_integrable ρ S hρ hSupp hPotential.continuous
  have heInt := compactCharge_fieldEnergy_integrable ρ S hρ hSupp hField.continuous
  refine ⟨hpInt, heInt, ?_⟩
  have hFinite (R : ℝ) (hR : 0 < R) :
      (∫ x, energyCutoff R x * ‖E x‖ ^ 2) =
        (4 * Real.pi) * (∫ x, energyCutoff R x * (φ x * ρ x)) + ∑ i, errI R i := by
    let χ := energyCutoff R
    let A (i : Fin 3) (x : VlasovVelocity3) :=
      (χ x * φ x) * fderiv ℝ (Ec i) x (e i)
    let F (i : Fin 3) (x : VlasovVelocity3) := χ x * (Ec i x) ^ 2
    have hχ := energyCutoff_contDiff R
    have hSuppχ := energyCutoff_support hR
    have hχφ : ContDiff ℝ 1 (fun x => χ x * φ x) := hχ.mul hPotential
    have hχφSupp : HasCompactSupport (fun x => χ x * φ x) := hSuppχ.mul_right
    have hA (i) : Integrable (A i) :=
      (hχφ.continuous.mul (((hEc i).continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hχφSupp.mul_right
    have hF (i) : Integrable (F i) :=
      (hχ.continuous.mul ((hEc i).continuous.pow 2)).integrable_of_hasCompactSupport
        hSuppχ.mul_right
    have hibp (i : Fin 3) : (∫ x, F i x) = (∫ x, A i x) + errI R i := by
      have hd : Integrable (fun x => fderiv ℝ (fun y => χ y * φ y) x (e i) * Ec i x) :=
        ((((hχφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
          (hEc i).continuous)).integrable_of_hasCompactSupport
            (hχφSupp.fderiv_apply ℝ (e i)).mul_right
      have herr : Integrable (err R i) :=
        ((hDc R i).mul (hPotential.continuous.mul (hEc i).continuous)).integrable_of_hasCompactSupport (hSuppχ.fderiv_apply ℝ (e i)).mul_right
      have hProd : Integrable (fun x => (χ x * φ x) * Ec i x) :=
        (hχφ.continuous.mul (hEc i).continuous).integrable_of_hasCompactSupport
          hχφSupp.mul_right
      have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        hd (hA i) hProd (fun x _ => hχφ.differentiable (by norm_num) x)
        (fun x _ => (hEc i).differentiable (by norm_num) x)
      have hDiff (x : VlasovVelocity3) :
          fderiv ℝ (fun y => χ y * φ y) x (e i) * Ec i x = err R i x - F i x := by
        rw [fderiv_fun_mul (hχ.differentiable (by norm_num) x)
          (hPotential.differentiable (by norm_num) x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        change (χ x * fderiv ℝ φ x (e i) + φ x * D R i x) * Ec i x = _
        have hgrad : fderiv ℝ φ x (e i) = -Ec i x := hGradient x i
        rw [hgrad]
        dsimp only [err, F]
        ring
      change (∫ x, A i x) = -(∫ x, fderiv ℝ (fun y => χ y * φ y) x (e i) * Ec i x) at hParts
      simp_rw [hDiff] at hParts
      rw [integral_sub herr (hF i)] at hParts
      change (∫ x, A i x) = -(errI R i - ∫ x, F i x) at hParts
      linarith
    calc
      (∫ x, energyCutoff R x * ‖E x‖ ^ 2) = ∑ i, ∫ x, F i x := by
        rw [← integral_finsetSum _ (fun i _ => hF i)]
        apply integral_congr_ae
        exact .of_forall fun x => by
          simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, F, χ, Ec]
      _ = (∑ i, ∫ x, A i x) + ∑ i, errI R i := by
        simp only [hibp, Finset.sum_add_distrib]
      _ = (4 * Real.pi) * (∫ x, energyCutoff R x * (φ x * ρ x)) + ∑ i, errI R i := by
        rw [← integral_finsetSum _ (fun i _ => hA i), ← integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards [hGauss] with x hx
        change (∑ i, A i x) = (4 * Real.pi) * (χ x * (φ x * ρ x))
        dsimp only [A]
        rw [← Finset.mul_sum]
        change (χ x * φ x) * (∑ i : Fin 3, fderiv ℝ (Ec i) x (e i)) = _
        rw [show (∑ i : Fin 3, fderiv ℝ (Ec i) x (e i)) = (4 * Real.pi) * ρ x from hx]
        ring
  obtain ⟨B, hB, hBound⟩ := energyCutoff_deriv_bound
  have hErrBound (R : ℝ) (hR : 0 < R) (hRS : 2 * S ≤ R) (i : Fin 3) :
      ‖errI R i‖ ≤ (32 * Real.pi * Real.log 2 * (∫ y, |ρ y|) ^ 2 * B) / R := by
    let Ω : Set VlasovVelocity3 := {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}
    have hΩ : MeasurableSet Ω := (measurableSet_Ioo (a := R) (b := 2 * R)).preimage
      continuous_norm.measurable
    have hs : Ω.indicator (err R i) = err R i := by
      funext x
      by_cases hx : x ∈ Ω
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        change ¬ (R < ‖x‖ ∧ ‖x‖ < 2 * R) at hx
        simp [err, D, energyCutoff_deriv_zero hR hx]
    obtain ⟨_, hEst⟩ := vlasov_compact_charge_coulomb_cutoff_error ρ (D R i) S B R i
      hB hR hRS hρ hSupp (hDc R i).aestronglyMeasurable (fun x _ _ => hBound R hR x i)
    change ‖∫ x, err R i x‖ ≤ _
    rw [← hs, integral_indicator hΩ]
    exact (norm_integral_le_integral_norm (err R i)).trans (by
      simpa only [Real.norm_eq_abs] using hEst)
  have hErr (i : Fin 3) : Tendsto (fun R : ℝ => errI R i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun R => (32 * Real.pi * Real.log 2 * (∫ y, |ρ y|) ^ 2 * B) / R)
      (.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 * S + 1)] with R hR
      exact hErrBound R (by linarith) (by linarith) i
    · let C : ℝ := 32 * Real.pi * Real.log 2 * (∫ y, |ρ y|) ^ 2 * B
      have hInv : Tendsto (fun R : ℝ => C * R⁻¹) atTop (𝓝 (C * 0)) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
      rw [mul_zero] at hInv
      simpa only [C, div_eq_mul_inv] using hInv
  have hSum : Tendsto (fun R : ℝ => ∑ i, errI R i) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ => hErr i))
  have hL := energyCutoff_integral_tendsto _ heInt
  have hRight := ((energyCutoff_integral_tendsto _ hpInt).const_mul (4 * Real.pi)).add hSum
  rw [add_zero] at hRight
  apply tendsto_nhds_unique hL
  apply hRight.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (hFinite R (zero_lt_one.trans_le hR)).symm

end Coelestis.Plasma
