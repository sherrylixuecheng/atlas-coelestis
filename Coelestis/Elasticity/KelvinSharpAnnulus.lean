import Coelestis.Elasticity.KelvinStressPointSource
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-21 · Kelvin stress balance on a sharp annulus

For the three-dimensional isotropic Kelvin displacement with μ > 0, ν < 1/2
and (1 − 2ν) λ = 2μν, integrate one row of the actual Fréchet stress against
the gradient of an arbitrary C¹ scalar test on the annulus 0 < a < ‖x‖ < b.
The result is the two weighted traction integrals, with the inner sphere
oriented toward the pole and the outer sphere oriented away from it.

A smooth cutoff of each exterior region turns the punctured weak balance
into a volume integral and a weighted traction layer. The layers have unit
mass and converge to their boundary traces. Subtraction gives the exact
annulus identity. The statement concerns concentric spheres about the pole.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

open Filter
open scoped Topology RealInnerProductSpace

local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

private lemma norm_unit (n : S₂) : ‖n.val‖ = 1 := by
  have hn := n.property
  simpa only [mem_sphere, dist_zero_right] using hn

private lemma radial_unit (x : E₃) (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  have hn := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private lemma sharp_weighted_flux_continuous (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    ContinuousOn (fun r => kelvinWeightedSurfaceFlux μ lam ν r F φ i) (Ioi (0 : ℝ)) := by
  let K (n : S₂) := ((4 * ν - 2) * F i -
    6 * (((fun j => n.val j) ⬝ᵥ F) * n.val i)) / (16 * Real.pi * (1 - ν))
  have hc (j : Fin 3) : Continuous (fun n : S₂ => n.val j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp continuous_subtypeVal
  have hdot : Continuous (fun n : S₂ => (fun j => n.val j) ⬝ᵥ F) :=
    continuous_finsetSum _ (fun j _ => (hc j).mul continuous_const)
  have hK : Continuous K :=
    (continuous_const.sub ((hdot.mul (hc i)).const_mul 6)).div_const _
  let H (r : ℝ) (n : S₂) := K n * φ (r • n.val)
  have hH : Continuous (Function.uncurry H) :=
    (hK.comp continuous_snd).mul
      (hφ.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)))
  let : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
  have hInt : Continuous (fun r => ∫ n : S₂, H r n ∂ω₂) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ω₂) hH isCompact_univ)
  refine hInt.continuousOn.congr fun r hr => ?_
  have hr' : 0 < r := hr
  unfold kelvinWeightedSurfaceFlux
  apply integral_congr_ae
  filter_upwards with n
  have hsq : ‖n.val‖ ^ 2 = 1 := by rw [norm_unit n, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  rw [kelvin_sphere_traction_formula μ lam ν r F _ hμ hν hr' hLam hsq i]
  dsimp only [H, K]
  have hν' : 1 - ν ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, hμ.ne', hr'.ne', hν']

private noncomputable def cutoffProfile (c ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - c ^ 2) / ((c + ε) ^ 2 - c ^ 2))

private noncomputable def cutoffDerivative (c ε r : ℝ) : ℝ :=
  deriv (cutoffProfile c ε) (r ^ 2) * (2 * r)

private noncomputable def cutoffField (c ε : ℝ) (x : E₃) : ℝ :=
  cutoffProfile c ε (‖x‖ ^ 2)

private lemma cutoffProfile_smooth (c ε : ℝ) : ContDiff ℝ 2 (cutoffProfile c ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma cutoffDerivative_continuous (c ε : ℝ) : Continuous (cutoffDerivative c ε) :=
  (((cutoffProfile_smooth c ε).continuous_deriv (by norm_num)).comp (continuous_id.pow 2)).mul
    (continuous_const.mul continuous_id)

private lemma cutoffField_smooth (c ε : ℝ) : ContDiff ℝ 2 (cutoffField c ε) :=
  (cutoffProfile_smooth c ε).comp (contDiff_norm_sq ℝ)

private lemma cutoffField_bounds (c ε : ℝ) (x : E₃) : cutoffField c ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma cutoffDenom_pos (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    0 < (c + ε) ^ 2 - c ^ 2 := by
  nlinarith [mul_pos hc hε, sq_nonneg ε]

private lemma cutoffProfile_zero (c ε t : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (ht : t ≤ c ^ 2) : cutoffProfile c ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (cutoffDenom_pos c ε hc hε).le)

private lemma cutoffProfile_one (c ε t : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (ht : (c + ε) ^ 2 ≤ t) : cutoffProfile c ε t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (cutoffDenom_pos c ε hc hε)).2
  linarith

private lemma cutoffDerivative_nonneg (c ε r : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hr : 0 ≤ r) : 0 ≤ cutoffDerivative c ε r := by
  have hm : Monotone (cutoffProfile c ε) :=
    Real.smoothTransition.monotone.comp fun a b h =>
      div_le_div_of_nonneg_right (sub_le_sub_right h _) (cutoffDenom_pos c ε hc hε).le
  exact mul_nonneg hm.deriv_nonneg (by positivity)

private lemma cutoffDerivative_zero_off_shell (c ε r : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hr : 0 ≤ r) (hout : r ∉ Ioo (c - ε) (c + 2 * ε)) :
    cutoffDerivative c ε r = 0 := by
  have hcases : r ≤ c - ε ∨ c + 2 * ε ≤ r := by
    simpa only [mem_Ioo, not_and_or, not_lt] using hout
  rcases hcases with hleft | hright
  · have hs : r ^ 2 < c ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have heq : cutoffProfile c ε =ᶠ[𝓝 (r ^ 2)] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact cutoffProfile_zero c ε t hc hε ht.le
    simp only [cutoffDerivative, heq.deriv_eq, deriv_const, zero_mul]
  · have hs : (c + ε) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have heq : cutoffProfile c ε =ᶠ[𝓝 (r ^ 2)] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact cutoffProfile_one c ε t hc hε ht.le
    simp only [cutoffDerivative, heq.deriv_eq, deriv_const, zero_mul]

private lemma cutoffDerivative_mass (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (hεc : ε < c) :
    (∫ r in Ioo (c - ε) (c + 2 * ε), cutoffDerivative c ε r) = 1 := by
  have hle : c - ε ≤ c + 2 * ε := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hd (r : ℝ) : HasDerivAt (fun t => cutoffProfile c ε (t ^ 2)) (cutoffDerivative c ε r) r := by
    change HasDerivAt (cutoffProfile c ε ∘ fun t : ℝ => t ^ 2) (cutoffDerivative c ε r) r
    have h := ((cutoffProfile_smooth c ε).differentiable (by norm_num) (r ^ 2)).hasDerivAt
    refine (h.comp r (hasDerivAt_pow 2 r)).congr_deriv ?_
    norm_num [cutoffDerivative]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((cutoffDerivative_continuous c ε).intervalIntegrable _ _)]
  rw [cutoffProfile_one c ε _ hc hε (sq_le_sq' (by linarith) (by linarith)),
    cutoffProfile_zero c ε _ hc hε (sq_le_sq' (by linarith) (by linarith)), sub_zero]

private lemma cutoff_shell_limit (G : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hG : ContinuousOn G (Ioi (0 : ℝ))) :
    Tendsto (fun ε => ∫ r in Ioo (c - ε) (c + 2 * ε), cutoffDerivative c ε r * G r)
      (𝓝[>] 0) (𝓝 (G c)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hGc : ContinuousAt G c := hG.continuousAt (Ioi_mem_nhds hc)
  obtain ⟨u, hu, hclose⟩ := Metric.continuousAt_iff.mp hGc (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hc (show 0 < u / 3 by positivity))] with ε hε
  have hεc : ε < c := hε.2.trans_le (min_le_left _ _)
  have hεu : ε < u / 3 := hε.2.trans_le (min_le_right _ _)
  let J := Ioo (c - ε) (c + 2 * ε)
  have hsub : Icc (c - ε) (c + 2 * ε) ⊆ Ioi (0 : ℝ) := fun _ hr =>
    (sub_pos.mpr hεc).trans_le hr.1
  have hq : IntegrableOn (cutoffDerivative c ε) J :=
    ((cutoffDerivative_continuous c ε).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hqG : IntegrableOn (fun r => cutoffDerivative c ε r * G r) J :=
    (((cutoffDerivative_continuous c ε).continuousOn.mul (hG.mono hsub)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmass : (∫ r in J, cutoffDerivative c ε r) = 1 :=
    cutoffDerivative_mass c ε hc hε.1 hεc
  have heq : (∫ r in J, cutoffDerivative c ε r * G r) - G c =
      ∫ r in J, cutoffDerivative c ε r * (G r - G c) := by
    simp_rw [mul_sub]
    rw [integral_sub hqG (hq.mul_const (G c)), integral_mul_const, hmass, one_mul]
  change dist (∫ r in J, cutoffDerivative c ε r * G r) (G c) < δ
  rw [Real.dist_eq, heq, ← Real.norm_eq_abs]
  have hB : ∀ᵐ r ∂volume.restrict J,
      ‖cutoffDerivative c ε r * (G r - G c)‖ ≤ (δ / 2) * cutoffDerivative c ε r := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J)] with r hr
    have hp : 0 < r := (sub_pos.mpr hεc).trans hr.1
    have hdist : dist r c < u := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hq0 := cutoffDerivative_nonneg c ε r hc hε.1 hp.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa only [← Real.dist_eq] using (hclose hdist).le) hq0
  refine (norm_integral_le_of_norm_le (hq.const_mul (δ / 2)) hB).trans_lt ?_
  rw [integral_const_mul, hmass, mul_one]
  exact half_lt_self hδ

private lemma cutoffField_gradient (c ε : ℝ) (x : E₃) (j : Fin 3) :
    fderiv ℝ (cutoffField c ε) x (e₃ j) = deriv (cutoffProfile c ε) (‖x‖ ^ 2) * (2 * x j) := by
  have hf := ((cutoffProfile_smooth c ε).differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt
  have h := hf.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show fderiv ℝ (cutoffField c ε) x = _ from h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial]
  ring

private lemma stress_cutoff_radial (μ lam ν c ε : ℝ) (F : Fin 3 → ℝ) (x : E₃) (i : Fin 3) :
    (∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ (cutoffField c ε) x (e₃ j)) =
      cutoffDerivative c ε ‖x‖ * kelvinRadialTraction μ lam ν F x i := by
  by_cases hx : x = 0
  · simp [hx, cutoffDerivative, cutoffField_gradient]
  have hr := norm_pos_iff.mpr hx
  let n : S₂ := ⟨‖x‖⁻¹ • x, by
    simp only [mem_sphere, dist_zero_right, radial_unit x hx]⟩
  have hpoint : ‖x‖ • n.val = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have htrace :
      (∑ j, kelvinFrechetStress μ lam ν F x i j * n.val j) =
        kelvinRadialTraction μ lam ν F x i := by
    have h := kelvin_frechet_stress_radial_trace μ lam ν ‖x‖ F hr n i
    rw [hpoint] at h
    exact h
  rw [← htrace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cutoffField_gradient]
  change _ = (deriv (cutoffProfile c ε) (‖x‖ ^ 2) * (2 * ‖x‖)) *
    (kelvinFrechetStress μ lam ν F x i j * (‖x‖⁻¹ • x) j)
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne']

private lemma kelvin_exterior_weak_balance (μ lam ν c : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hc : 0 < c)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcompact : HasCompactSupport φ) (i : Fin 3) :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioi c,
      ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) =
        -kelvinWeightedSurfaceFlux μ lam ν c F φ i := by
  let σ (x : E₃) (j : Fin 3) := kelvinFrechetStress μ lam ν F x i j
  let G (x : E₃) := ∑ j, σ x j * fderiv ℝ φ x (e₃ j)
  let W (r : ℝ) := kelvinWeightedSurfaceFlux μ lam ν r F φ i
  let R (ε : ℝ) := ∫ r in Ioo (c - ε) (c + 2 * ε), cutoffDerivative c ε r * W r
  have hG : Integrable G :=
    (kelvin_frechet_stress_point_source μ lam ν F hμ hν hLam φ hφ hcompact i).1
  have hbulk_integrable (ε : ℝ) : Integrable (fun x => cutoffField c ε x * G x) :=
    hG.bdd_mul (cutoffField_smooth c ε).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutoffField_bounds c ε x).1]
        exact (cutoffField_bounds c ε x).2)
  have hbalance (ε : ℝ) (hε : 0 < ε) (hεc : ε < c) :
      (∫ x : E₃, cutoffField c ε x * G x) + R ε = 0 := by
    let C := cutoffField c ε
    let q := cutoffDerivative c ε
    let ψ := fun x : E₃ => φ x * C x
    let T := fun x : E₃ => q ‖x‖ * kelvinRadialTraction μ lam ν F x i * φ x
    have hC : ContDiff ℝ 1 C := (cutoffField_smooth c ε).of_le (by norm_num)
    have hψ : ContDiff ℝ 1 ψ := hφ.mul hC
    have hcompactψ : HasCompactSupport ψ := hcompact.mul_right
    have hawayψ : (0 : E₃) ∉ tsupport ψ := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [Metric.ball_mem_nhds (0 : E₃) hc] with x hx
      have hr : ‖x‖ < c := by simpa only [mem_ball, dist_zero_right] using hx
      have hz := cutoffProfile_zero c ε (‖x‖ ^ 2) hc hε
        ((sq_lt_sq' (by linarith [norm_nonneg x]) hr).le)
      change φ x * cutoffProfile c ε (‖x‖ ^ 2) = (0 : ℝ)
      rw [hz, mul_zero]
    have hT (x : E₃) : (∑ j, σ x j * (φ x * fderiv ℝ C x (e₃ j))) = T x := by
      calc
        _ = (∑ j, σ x j * fderiv ℝ C x (e₃ j)) * φ x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [stress_cutoff_radial μ lam ν c ε F x i]
    have hψderiv (x : E₃) : (∑ j, σ x j * fderiv ℝ ψ x (e₃ j)) = C x * G x + T x := by
      have hd : fderiv ℝ ψ x = φ x • fderiv ℝ C x + C x • fderiv ℝ φ x :=
        fderiv_fun_mul (hφ.differentiable (by norm_num) x) (hC.differentiable (by norm_num) x)
      simp only [hd, add_apply, smul_apply, smul_eq_mul]
      change _ = C x * (∑ j, σ x j * fderiv ℝ φ x (e₃ j)) + T x
      rw [← hT, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hintψ : Integrable (fun x : E₃ => ∑ j, σ x j * fderiv ℝ ψ x (e₃ j)) :=
      (kelvin_frechet_stress_point_source μ lam ν F hμ hν hLam ψ hψ hcompactψ i).1
    have hintT : Integrable T := by
      apply (hintψ.sub (hbulk_integrable ε)).congr
      exact ae_of_all _ fun x => by
        change (∑ j, σ x j * fderiv ℝ ψ x (e₃ j)) - C x * G x = T x
        rw [hψderiv, add_sub_cancel_left]
    have h0 := kelvin_punctured_stress_weak_balance μ lam ν F hLam ψ hψ hcompactψ hawayψ i
    change (∫ x, ∑ j, σ x j * fderiv ℝ ψ x (e₃ j)) = 0 at h0
    simp_rw [hψderiv] at h0
    rw [integral_add (hbulk_integrable ε) hintT] at h0
    let J := (fun x : E₃ => ‖x‖) ⁻¹' Ioo (c - ε) (c + 2 * ε)
    have hJ : MeasurableSet J := measurable_norm measurableSet_Ioo
    have hT_eq : (∫ x, T x) = ∫ x in J, T x := by
      rw [← integral_indicator hJ]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ J
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hz := cutoffDerivative_zero_off_shell c ε ‖x‖ hc hε (norm_nonneg _) hx
        simp only [T, q, hz, zero_mul]
    rw [hT_eq, kelvin_annular_weighted_traction μ lam ν (c - ε) (c + 2 * ε) F
      hμ hν (sub_pos.mpr hεc) (by linarith) hLam q (cutoffDerivative_continuous c ε)
      φ hφ.continuous i] at h0
    exact h0
  let U := (fun x : E₃ => ‖x‖) ⁻¹' Ioi c
  have hU : MeasurableSet U := measurable_norm measurableSet_Ioi
  have hbulk_lim : Tendsto (fun ε => ∫ x : E₃, cutoffField c ε x * G x)
      (𝓝[>] 0) (𝓝 (∫ x in U, G x)) := by
    rw [← integral_indicator hU]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖G x‖)
    · exact Eventually.of_forall fun ε => (hbulk_integrable ε).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoffField_bounds c ε x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoffField_bounds c ε x).2
    · exact hG.norm
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ U
      · have hr : c < ‖x‖ := hx
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with ε hε
        have hs : (c + ε) ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x, hε.1]) (by linarith [hε.2])
        simp only [indicator_of_mem hx, cutoffField,
          cutoffProfile_one c ε _ hc hε.1 hs, one_mul]
      · have hr : ‖x‖ ≤ c := le_of_not_gt hx
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hs : ‖x‖ ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hr
        simp only [indicator_of_notMem hx, cutoffField,
          cutoffProfile_zero c ε _ hc hε hs, zero_mul]
  have hRlim : Tendsto R (𝓝[>] 0) (𝓝 (W c)) :=
    cutoff_shell_limit W c hc
      (sharp_weighted_flux_continuous μ lam ν F hμ hν hLam φ hφ.continuous i)
  have hsum := hbulk_lim.add hRlim
  have hz : (fun ε => (∫ x : E₃, cutoffField c ε x * G x) + R ε) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
    exact hbalance ε hε.1 hε.2
  have h := tendsto_nhds_unique hsum (tendsto_const_nhds.congr' hz.symm)
  change (∫ x in U, G x) + W c = (0 : ℝ) at h
  exact eq_neg_of_add_eq_zero_left h

/-- The stress-gradient pairing on a sharp Kelvin annulus equals the
outer weighted flux minus the inner weighted flux. -/
theorem kelvin_frechet_stress_sharp_annulus (μ lam ν a b : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin 3) :
    IntegrableOn (fun x : E₃ => ∑ j, kelvinFrechetStress μ lam ν F x i j *
      fderiv ℝ φ x (e₃ j)) ((fun x : E₃ => ‖x‖) ⁻¹' Ioo a b) ∧
      (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b,
        ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) =
        kelvinWeightedSurfaceFlux μ lam ν b F φ i -
          kelvinWeightedSurfaceFlux μ lam ν a F φ i := by
  let B : ContDiffBump (0 : E₃) :=
    { rIn := b + 1
      rOut := b + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let ψ := fun x : E₃ => φ x * B x
  have hψ : ContDiff ℝ 1 ψ := hφ.mul B.contDiff
  have hcompactψ : HasCompactSupport ψ := B.hasCompactSupport.mul_left
  have hψnear (x : E₃) (hx : ‖x‖ ≤ b) : ψ =ᶠ[𝓝 x] φ := by
    have hball : x ∈ ball 0 B.rIn := by
      simp only [mem_ball, dist_zero_right, B]
      linarith
    filter_upwards [B.eventuallyEq_one_of_mem_ball hball] with y hy
    change B y = (1 : ℝ) at hy
    change φ y * B y = φ y
    rw [hy, mul_one]
  let G (f : E₃ → ℝ) (x : E₃) :=
    ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ f x (e₃ j)
  let J := (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b
  have hJ : MeasurableSet J := measurable_norm measurableSet_Ioo
  have hGψ : Integrable (G ψ) :=
    (kelvin_frechet_stress_point_source μ lam ν F hμ hν hLam ψ hψ hcompactψ i).1
  have heq : EqOn (G ψ) (G φ) J := by
    intro x hx
    change ‖x‖ ∈ Ioo a b at hx
    simp only [G, (hψnear x hx.2.le).fderiv_eq]
  refine ⟨hGψ.integrableOn.congr_fun heq hJ, ?_⟩
  change (∫ x in J, G φ x) = _
  rw [← setIntegral_congr_fun hJ heq]
  let A := (fun x : E₃ => ‖x‖) ⁻¹' Ioi a
  let C := (fun x : E₃ => ‖x‖) ⁻¹' Ioi b
  have hC : MeasurableSet C := measurable_norm measurableSet_Ioi
  have hCA : C ⊆ A := fun _ hx => hab.trans hx
  have hAC : A ∩ C = C := inter_eq_right.mpr hCA
  have hsplit := integral_inter_add_sdiff hC (hGψ.integrableOn (s := A))
  rw [hAC] at hsplit
  have hsphere : (volume : Measure E₃) (sphere 0 b) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume 0 (ha.trans hab).ne'
  have hJae : A \ C =ᵐ[(volume : Measure E₃)] J := by
    have hnot : ∀ᵐ x : E₃ ∂volume, x ∉ sphere (0 : E₃) b := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hsphere
    filter_upwards [hnot] with x hx
    have hx' : ‖x‖ ≠ b := by simpa only [mem_sphere, dist_zero_right] using hx
    change (a < ‖x‖ ∧ ¬ b < ‖x‖) ↔ a < ‖x‖ ∧ ‖x‖ < b
    exact and_congr_right fun _ => not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left hx'))
  rw [setIntegral_congr_set hJae] at hsplit
  have hA := kelvin_exterior_weak_balance μ lam ν a F hμ hν ha hLam ψ hψ hcompactψ i
  have hB := kelvin_exterior_weak_balance μ lam ν b F hμ hν (ha.trans hab) hLam
    ψ hψ hcompactψ i
  change (∫ x in A, G ψ x) = _ at hA
  change (∫ x in C, G ψ x) = _ at hB
  have hflux (r : ℝ) (hr : 0 < r) (hrb : r ≤ b) :
      kelvinWeightedSurfaceFlux μ lam ν r F ψ i =
        kelvinWeightedSurfaceFlux μ lam ν r F φ i := by
    unfold kelvinWeightedSurfaceFlux
    apply integral_congr_ae
    filter_upwards with n
    have hnorm : ‖r • n.val‖ = r := by
      rw [norm_smul, norm_unit n, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    have hnr : ‖r • n.val‖ ≤ b := by simpa only [hnorm] using hrb
    rw [(hψnear _ hnr).eq_of_nhds]
  rw [hflux a ha hab.le] at hA
  rw [hflux b (ha.trans hab) le_rfl] at hB
  linarith only [hsplit, hA, hB]

end Coelestis.Elasticity
