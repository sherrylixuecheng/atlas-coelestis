import Coelestis.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# EA-14 · Halfspace limit of the ellipsoid's tested stress

Under positive rescaling about an interface point, the confocal level
selects the two oriented halfspaces given by its linearization. The
separating hyperplane is volume-null. Continuous one-sided stress
branches have bounded rescaled pairings against a compactly supported
test, so dominated convergence gives the constant halfspace limit.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- The outward conormal of the ellipsoid, scaled by one half of the level gradient. -/
noncomputable def eshelbyEllipsoidConormal (a x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  x i / a i ^ 2

private abbrev X := Fin 3 → ℝ

/-- The ellipsoid interface conormal is nonzero for positive semiaxes. -/
theorem eshelby_ellipsoid_conormal_ne_zero (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1) : eshelbyEllipsoidConormal a x ≠ 0 := by
  intro h
  have hx₀ : x = 0 := by
    funext i
    have hi : x i / a i ^ 2 = 0 := congrFun h i
    exact (div_eq_zero_iff.mp hi).resolve_right (sq_pos_of_pos (ha i)).ne'
  norm_num [hx₀, eshelbyConfocalLevel] at hx

private theorem dot_hyperplane_null (n : X) (hn : n ≠ 0) :
    (volume : Measure X) {z | ∑ j, n j * z j = 0} = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let S : Set X := {z | ∑ j, n j * z j = 0}
  have hC : Continuous (fun z : X => ∑ j, n j * z j) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hS : MeasurableSet S := (isClosed_eq hC continuous_const).measurableSet
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hMP : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  change (volume : Measure X) S = 0
  rw [← hMP.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (hS.preimage e.measurable)]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Eventually.of_forall fun q => ?_
  let T : Set ℝ := {t | ∑ j, n j * (i.insertNth t q : X) j = 0}
  change (volume : Measure ℝ) T = 0
  rcases T.eq_empty_or_nonempty with hT | ⟨t₀, ht₀⟩
  · simp [hT]
  have hEq (t : ℝ) (ht : t ∈ T) :
      n i * t + ∑ j : Fin 2, n (i.succAbove j) * q j = 0 := by
    change (∑ j, n j * (i.insertNth t q : X) j) = 0 at ht
    rw [Fin.sum_univ_succAbove _ i] at ht
    simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using ht
  apply measure_mono_null (t := {t₀}) _ (measure_singleton t₀)
  intro t ht
  change t = t₀
  apply mul_left_cancel₀ hi
  linarith only [hEq t ht, hEq t₀ ht₀]

private theorem level_expand (a x z : X) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1) (ε : ℝ) :
    eshelbyConfocalLevel a (x + ε • z) 0 - 1 =
      ε * (2 * (∑ j, eshelbyEllipsoidConormal a x j * z j) +
        ε * eshelbyConfocalLevel a z 0) := by
  have hTerm (j : Fin 3) :
      (x j + ε * z j) ^ 2 / (a j ^ 2) =
        x j ^ 2 / (a j ^ 2) + (2 * ε) * (eshelbyEllipsoidConormal a x j * z j) +
          ε ^ 2 * (z j ^ 2 / (a j ^ 2)) := by unfold eshelbyEllipsoidConormal; ring
  unfold eshelbyConfocalLevel at hx ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero] at hx ⊢
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx]
  ring

private theorem near_sign (a x z : X) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1)
    (hz : (∑ j, eshelbyEllipsoidConormal a x j * z j) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1 ↔ ∑ j, eshelbyEllipsoidConormal a x j * z j ≤ 0) := by
  let c := ∑ j, eshelbyEllipsoidConormal a x j * z j
  let Q := eshelbyConfocalLevel a z 0
  let B (ε : ℝ) := 2 * c + ε * Q
  have hB : Continuous B := continuous_const.add (continuous_id.mul continuous_const)
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hn' : c < 0 := hn
    have hB₀ : B 0 < 0 := by
      simpa only [B, zero_mul, add_zero] using mul_neg_of_pos_of_neg (show (0 : ℝ) < 2 from two_pos) hn'
    have hBn : ∀ᶠ ε in 𝓝 (0 : ℝ), B ε < 0 :=
      hB.continuousAt.eventually_lt continuousAt_const hB₀
    filter_upwards [hε, hBn.filter_mono nhdsWithin_le_nhds] with ε hε' hB'
    rw [← sub_nonpos, level_expand a x z ha hx ε]
    exact iff_of_true (mul_nonpos_of_nonneg_of_nonpos hε'.le hB'.le) hn.le
  · have hp' : 0 < c := hp
    have hB₀ : 0 < B 0 := by
      simpa only [B, zero_mul, add_zero] using mul_pos (show (0 : ℝ) < 2 from two_pos) hp'
    have hBp : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < B ε :=
      continuousAt_const.eventually_lt hB.continuousAt hB₀
    filter_upwards [hε, hBp.filter_mono nhdsWithin_le_nhds] with ε hε' hB'
    rw [← sub_nonpos, level_expand a x z ha hx ε]
    exact iff_of_false (mul_pos hε' hB').not_ge hp.not_ge

/-- Rescaled local stress pairings converge to the tested constant halfspace stresses. -/
theorem eshelby_ellipsoid_stress_halfspace_limit (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1) (Fm Fp : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hm : Measurable Fm) (hp : Measurable Fp) (hmx : ContinuousAt Fm x) (hpx : ContinuousAt Fp x)
    (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ z,
      ∑ j : Fin 3, (if eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1 then Fm (x + ε • z) j
        else Fp (x + ε • z) j) * fderiv ℝ φ z (Pi.single j 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, ∑ j : Fin 3,
        (if (∑ k, eshelbyEllipsoidConormal a x k * z k) ≤ 0 then Fm x j else Fp x j) *
          fderiv ℝ φ z (Pi.single j 1))) := by
  classical
  let H (z : X) := ∑ j, eshelbyEllipsoidConormal a x j * z j
  let K := tsupport φ
  let D (j : Fin 3) (z : X) := fderiv ℝ φ z (Pi.single j 1)
  let I (ε : ℝ) (z : X) := ∑ j, (if eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1 then
    Fm (x + ε • z) j else Fp (x + ε • z) j) * D j z
  let I₀ (z : X) := ∑ j, (if H z ≤ 0 then Fm x j else Fp x j) * D j z
  have hD (j : Fin 3) : Continuous (D j) := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLevel : Continuous (fun z : X => eshelbyConfocalLevel a z 0) := by
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum Finset.univ fun j _ => ((continuous_apply j).pow 2).div_const _
  have hMeas (ε : ℝ) : AEStronglyMeasurable (I ε) volume := by
    have hs : Continuous (fun z : X => ε • z) := continuous_id.const_smul ε
    have hTr : Continuous (fun z : X => x + ε • z) := continuous_const.add hs
    have hS : MeasurableSet {z : X | eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1} :=
      (isClosed_le (hLevel.comp hTr) continuous_const).measurableSet
    apply Measurable.aestronglyMeasurable
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (Measurable.ite hS ((measurable_pi_apply j).comp (hm.comp hTr.measurable))
      ((measurable_pi_apply j).comp (hp.comp hTr.measurable))).mul (hD j).measurable
  let M := max ‖Fm x‖ ‖Fp x‖ + 1
  have hM₀ : 0 ≤ M := by
    exact add_nonneg ((norm_nonneg _).trans (le_max_left _ _)) zero_le_one
  have hMB : ∀ᶠ y in 𝓝 x, ‖Fm y‖ ≤ M ∧ ‖Fp y‖ ≤ M := by
    have hm' : ‖Fm x‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
    have hp' : ‖Fp x‖ < M := (le_max_right _ _).trans_lt (lt_add_one _)
    filter_upwards [(hmx.norm.eventually_lt continuousAt_const hm'),
      (hpx.norm.eventually_lt continuousAt_const hp')] with y hy hy'
    exact ⟨hy.le, hy'.le⟩
  obtain ⟨r, hr, hNear⟩ := Metric.mem_nhds_iff.mp hMB
  have hK : IsCompact K := hφc
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let R' := max R 0
  have hR' : ∀ z ∈ K, ‖z‖ ≤ R' := fun z hz => (hR z hz).trans (le_max_left _ _)
  have hCut : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖ε‖ * R' < r := by
    have hC : Continuous (fun ε : ℝ => ‖ε‖ * R') := continuous_norm.mul continuous_const
    exact (hC.continuousAt.eventually_lt continuousAt_const (by simp [hr])).filter_mono nhdsWithin_le_nhds
  let bound := K.indicator (fun z => M * ∑ j, ‖D j z‖)
  have hBound : Integrable bound := by
    apply (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ => (hD j).norm)).continuousOn.integrableOn_compact hφc
  change Tendsto (fun ε => ∫ z, I ε z) (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, I₀ z))
  refine tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hMeas) ?_ hBound ?_
  · filter_upwards [hCut] with ε hε
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ K
    · have hdist : x + ε • z ∈ ball x r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact (mul_le_mul_of_nonneg_left (hR' z hz) (norm_nonneg _)).trans_lt hε
      obtain ⟨hm', hp'⟩ := hNear hdist
      have hCoordM (j : Fin 3) : ‖Fm (x + ε • z) j‖ ≤ M := (norm_le_pi_norm _ _).trans hm'
      have hCoordP (j : Fin 3) : ‖Fp (x + ε • z) j‖ ≤ M := (norm_le_pi_norm _ _).trans hp'
      have hCoord (j : Fin 3) :
          ‖(if eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1 then Fm (x + ε • z) j else Fp (x + ε • z) j)‖ ≤ M := by
        split
        · exact hCoordM j
        · exact hCoordP j
      rw [show bound z = M * ∑ j, ‖D j z‖ from indicator_of_mem hz _, Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hCoord j) (norm_nonneg _)
    · have hZ (j : Fin 3) : D j z = 0 := by
        unfold D
        rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
      simp [I, bound, hz, hZ]
  · have hNull : ∀ᵐ z : X ∂(volume : Measure X), H z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using dot_hyperplane_null (eshelbyEllipsoidConormal a x)
        (eshelby_ellipsoid_conormal_ne_zero a x ha hx)
    filter_upwards [hNull] with z hz
    have hShift : Tendsto (fun ε : ℝ => x + ε • z) (𝓝[>] 0) (𝓝 x) := by
      have hC : Continuous (fun ε : ℝ => x + ε • z) := continuous_const.add (continuous_id.smul continuous_const)
      have ht : Tendsto (fun ε : ℝ => x + ε • z) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • z)) :=
        hC.continuousAt
      simpa only [zero_smul, add_zero] using ht.mono_left nhdsWithin_le_nhds
    have hPhase := near_sign a x z ha hx hz
    have hEq : (fun ε => I ε z) =ᶠ[𝓝[>] 0]
        fun ε => ∑ j, (if H z ≤ 0 then Fm (x + ε • z) j else Fp (x + ε • z) j) * D j z := by
      filter_upwards [hPhase] with ε hε
      simp only [I, H, hε]
    refine Tendsto.congr' hEq.symm ?_
    by_cases hz' : H z ≤ 0
    · simp only [I₀, if_pos hz']
      exact tendsto_finsetSum _ fun j _ =>
        (((continuous_apply j).continuousAt.comp hmx).tendsto.comp hShift).mul tendsto_const_nhds
    · simp only [I₀, if_neg hz']
      exact tendsto_finsetSum _ fun j _ =>
        (((continuous_apply j).continuousAt.comp hpx).tendsto.comp hShift).mul tendsto_const_nhds

end Coelestis.Elasticity
