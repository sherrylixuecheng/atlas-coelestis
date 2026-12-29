import Coelestis.Elasticity.KelvinAnnularTraction
import Coelestis.Elasticity.KelvinPuncturedStressBalance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-21 · Point source of the actual Kelvin Lamé stress

The Fréchet-defined Kelvin stress in three-dimensional Euclidean space is
bounded by a constant times r⁻² off the pole. Against an arbitrary compactly
supported C¹ scalar test, its row paired with the test gradient is integrable
and has integral Fᵢ φ(0). Thus the weak divergence of the classical stress
is −Fᵢ δ₀, including tests supported through the origin.

The proof applies the punctured weak balance after multiplying the test
by an inner radial cutoff. Its derivative is a nonnegative shrinking shell
of unit mass. Annular polar integration and the weighted traction limit give
the shell contribution −Fᵢ φ(0), while the inverse-square bound permits
dominated convergence in the bulk. Identifying each first weak derivative
of the displacement separately with a classical derivative is outside this
statement.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

open Filter
open scoped Topology RealInnerProductSpace

local notation "P₃" => ({0}ᶜ : Set E₃)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

private lemma inverse_radius_eq (x : E₃) :
    kelvinInvRadius (fun j => x j) = ‖x‖⁻¹ := by
  rw [kelvinInvRadius, PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma kelvin_displacement_smul (μ ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (r : ℝ) (hr : 0 < r) (x : E₃) (i : Fin 3) :
    kelvinDisplacement μ ν F (fun j => (r • x) j) i =
      r⁻¹ * kelvinDisplacement μ ν F (fun j => x j) i := by
  by_cases hx : x = 0
  · simp [hx, kelvinDisplacement, PiLp.zero_apply, kelvinInvRadius]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hν' : 1 - ν ≠ 0 := by linarith
  have hd : (∑ j, (r • x) j * F j) = r * ∑ j, x j * F j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [kelvinDisplacement, kelvinDisplacement, inverse_radius_eq (r • x), inverse_radius_eq x,
    hd, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne', hn, hμ.ne', hν', Real.pi_ne_zero]

private lemma kelvin_stress_smul (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (r : ℝ) (hr : 0 < r) (x : E₃) (i j : Fin 3) :
    kelvinFrechetStress μ lam ν F (r • x) i j =
      (r ^ 2)⁻¹ * kelvinFrechetStress μ lam ν F x i j := by
  have hd (k l : Fin 3) :
      fderiv ℝ (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) k) (r • x) (e₃ l) =
        (r ^ 2)⁻¹ * fderiv ℝ
          (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) k) x (e₃ l) := by
    let U (y : E₃) := kelvinDisplacement μ ν F (fun p => y p) k
    have heq : (fun y : E₃ => U (r • y)) = r⁻¹ • U := by
      funext y
      exact kelvin_displacement_smul μ ν F hμ hν r hr y k
    have h := fderiv_comp_smul (f := U) (x := x) r
    rw [heq, fderiv_const_smul_field] at h
    have hD := congrArg (fun L : E₃ →L[ℝ] ℝ => L (e₃ l)) h
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul] at hD
    change fderiv ℝ U (r • x) (e₃ l) = (r ^ 2)⁻¹ * fderiv ℝ U x (e₃ l)
    apply (mul_left_cancel₀ hr.ne')
    rw [← hD]
    field_simp [hr.ne']
  simp only [kelvinFrechetStress, hd, ← Finset.mul_sum]
  ring

private lemma stress_continuousOn (μ lam ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :
    ContinuousOn (fun x : E₃ => kelvinFrechetStress μ lam ν F x i j) P₃ := by
  have hc (k : Fin 3) : ContDiff ℝ 2 (fun x : E₃ => x k) := by
    let c : E₃ →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) k
    exact c.contDiff
  have hnorm : ContDiffOn ℝ 2 (fun x : E₃ => ‖x‖) P₃ :=
    contDiffOn_id.norm ℝ fun _ hx => hx
  have hw : ContDiffOn ℝ 2 (fun x : E₃ => ‖x‖⁻¹) P₃ :=
    hnorm.inv fun _ hx => norm_ne_zero_iff.mpr hx
  have hdot : ContDiff ℝ 2 (fun x : E₃ => ∑ j, x j * F j) :=
    ContDiff.sum fun k _ => (hc k).mul contDiff_const
  have hu (k : Fin 3) : ContDiffOn ℝ 2
      (fun x : E₃ => kelvinDisplacement μ ν F (fun p => x p) k) P₃ := by
    simp only [kelvinDisplacement, inverse_radius_eq, div_eq_mul_inv]
    exact ((contDiffOn_const.mul hw).add
      (((hc k).contDiffOn.mul hdot.contDiffOn).mul (hw.pow 3))).mul contDiffOn_const
  have hd (k l : Fin 3) : ContinuousOn (fun x : E₃ => fderiv ℝ
      (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) k) x (e₃ l)) P₃ :=
    ((hu k).fderiv_of_isOpen isClosed_singleton.isOpen_compl
      (show (0 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuousOn.clm_apply
        continuous_const.continuousOn
  unfold kelvinFrechetStress
  exact (continuous_const.continuousOn.mul
    (continuousOn_finsetSum _ fun k _ => hd k k)).add
      (continuous_const.continuousOn.mul ((hd i j).add (hd j i)))

private lemma norm_unit (n : S₂) : ‖n.val‖ = 1 := by
  have hn := n.property
  simpa only [mem_sphere, dist_zero_right] using hn

private lemma radial_unit (x : E₃) (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  have hn := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

/-- Every component of the classical Kelvin stress has at most an inverse-square pole. -/
theorem kelvin_frechet_stress_inverse_square_bound (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E₃, x ≠ 0 →
      |kelvinFrechetStress μ lam ν F x i j| ≤ C * (‖x‖ ^ 2)⁻¹ := by
  have hs : sphere (0 : E₃) 1 ⊆ P₃ := by
    intro x hx
    have hnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    exact norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero)
  have hcont := ((stress_continuousOn μ lam ν F i j).mono hs).abs
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : E₃) 1).image_of_continuousOn hcont).bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  let n := ‖x‖⁻¹ • x
  have hn : n ∈ sphere (0 : E₃) 1 := by
    simpa only [mem_sphere, dist_zero_right] using radial_unit x hx
  have hr := norm_pos_iff.mpr hx
  have hx' : ‖x‖ • n = x := by
    rw [show n = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h := kelvin_stress_smul μ lam ν F hμ hν ‖x‖ hr n i j
  rw [hx'] at h
  rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 2)⁻¹), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM ⟨n, hn, rfl⟩).trans (le_max_left _ _)) (by positivity)

private lemma inverse_square_integrableOn (R : ℝ) :
    IntegrableOn (fun x : E₃ => (‖x‖ ^ 2)⁻¹) (ball 0 R) := by
  apply (integrableOn_fun_norm_addHaar (volume : Measure E₃) (f := fun r => (r ^ 2)⁻¹)).2
  simp only [finrank_euclideanSpace_fin, show 3 - 1 = 2 by decide, smul_eq_mul]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 R) := by
    refine integrableOn_const ?_ (by simp)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  refine hconst.congr_fun ?_ measurableSet_Ioo
  intro r hr
  exact (mul_inv_cancel₀ (pow_ne_zero 2 hr.1.ne')).symm

private lemma stress_aeStronglyMeasurable (μ lam ν : ℝ) (F : Fin 3 → ℝ) (i j : Fin 3) :
    AEStronglyMeasurable (fun x : E₃ => kelvinFrechetStress μ lam ν F x i j) := by
  have hm : MeasurableSet P₃ := (measurableSet_singleton (0 : E₃)).compl
  have h := (stress_continuousOn μ lam ν F i j).aestronglyMeasurable hm
    (μ := (volume : Measure E₃))
  rwa [restrict_compl_singleton] at h

private lemma nonzero_ae : ∀ᵐ x : E₃ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

private lemma stress_mul_integrable (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (i j : Fin 3)
    (g : E₃ → ℝ) (hg : Continuous g) (hcomp : HasCompactSupport g) :
    Integrable (fun x => kelvinFrechetStress μ lam ν F x i j * g x) := by
  obtain ⟨C, hC, hσ⟩ := kelvin_frechet_stress_inverse_square_bound μ lam ν F hμ hν i j
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball (0 : E₃)
  obtain ⟨M, hM⟩ := (hcomp.image hg.abs).bddAbove
  let A := max M 0
  have hAg (x : E₃) (hx : x ∈ tsupport g) : |g x| ≤ A :=
    (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let b := (ball (0 : E₃) R).indicator (fun x => (C * A) * (‖x‖ ^ 2)⁻¹)
  have hb : Integrable b := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (inverse_square_integrableOn R).const_mul (C * A)
  refine hb.mono' ((stress_aeStronglyMeasurable μ lam ν F i j).mul hg.aestronglyMeasurable) ?_
  filter_upwards [nonzero_ae] with x hx
  by_cases hgx : g x = 0
  · rw [hgx, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by dsimp [A]; positivity) _
  · have hxs : x ∈ tsupport g := subset_closure hgx
    change _ ≤ (ball (0 : E₃) R).indicator (fun x => (C * A) * (‖x‖ ^ 2)⁻¹) x
    rw [indicator_of_mem (hR hxs), Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (C * (‖x‖ ^ 2)⁻¹) * A :=
        mul_le_mul (hσ x hx) (hAg x hxs) (abs_nonneg _) (by positivity)
      _ = _ := by ring

private lemma continuous_weighted_flux_on_pos (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    ContinuousOn (fun r => kelvinWeightedSurfaceFlux μ lam ν r F φ i) (Ioi (0 : ℝ)) := by
  let K (n : S₂) := ∑ j, kelvinFrechetStress μ lam ν F n.val i j * n.val j
  have hk (j : Fin 3) : Continuous (fun n : S₂ => kelvinFrechetStress μ lam ν F n.val i j) :=
    (stress_continuousOn μ lam ν F i j).comp_continuous continuous_subtypeVal
      (fun n => norm_ne_zero_iff.mp (norm_unit n |>.symm ▸ one_ne_zero))
  have hc (j : Fin 3) : Continuous (fun n : S₂ => n.val j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp continuous_subtypeVal
  have hK : Continuous K := continuous_finsetSum _ fun j _ => (hk j).mul (hc j)
  let H (r : ℝ) (n : S₂) := K n * φ (r • n.val)
  have hH : Continuous (Function.uncurry H) :=
    (hK.comp continuous_snd).mul
      (hφ.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)))
  let : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
  have hInt : Continuous (fun r => ∫ n : S₂, H r n ∂ω₂) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ω₂) hH isCompact_univ)
  refine hInt.continuousOn.congr fun r hr => ?_
  unfold kelvinWeightedSurfaceFlux
  apply integral_congr_ae
  filter_upwards with n
  have hr' : 0 < r := hr
  rw [← kelvin_frechet_stress_radial_trace μ lam ν r F hr' n i]
  simp only [H, K, kelvin_stress_smul μ lam ν F hμ hν r hr', mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr'.ne'), one_mul]

private noncomputable def cutoffProfile (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - ε ^ 2) / (3 * ε ^ 2))

private noncomputable def cutoffDerivative (ε r : ℝ) : ℝ :=
  deriv (cutoffProfile ε) (r ^ 2) * (2 * r)

private noncomputable def cutoffField (ε : ℝ) (x : E₃) : ℝ :=
  cutoffProfile ε (‖x‖ ^ 2)

private lemma cutoffProfile_smooth (ε : ℝ) : ContDiff ℝ 2 (cutoffProfile ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma cutoffDerivative_continuous (ε : ℝ) : Continuous (cutoffDerivative ε) :=
  (((cutoffProfile_smooth ε).continuous_deriv (by norm_num)).comp (continuous_id.pow 2)).mul
    (continuous_const.mul continuous_id)

private lemma cutoffField_smooth (ε : ℝ) : ContDiff ℝ 2 (cutoffField ε) :=
  (cutoffProfile_smooth ε).comp (contDiff_norm_sq ℝ)

private lemma cutoffField_bounds (ε : ℝ) (x : E₃) : cutoffField ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma cutoffProfile_zero (ε : ℝ) (t : ℝ) (ht : t ≤ ε ^ 2) :
    cutoffProfile ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))

private lemma cutoffProfile_one (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : (2 * ε) ^ 2 ≤ t) :
    cutoffProfile ε t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (show 0 < 3 * ε ^ 2 by positivity)).2
  nlinarith only [ht]

private lemma cutoffDerivative_nonneg (ε : ℝ) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ cutoffDerivative ε r := by
  have hm : Monotone (cutoffProfile ε) :=
    Real.smoothTransition.monotone.comp fun a b h =>
      div_le_div_of_nonneg_right (sub_le_sub_right h _) (by positivity)
  exact mul_nonneg hm.deriv_nonneg (by positivity)

private lemma cutoffDerivative_zero_left (ε r : ℝ) (hr : r ^ 2 < ε ^ 2) :
    cutoffDerivative ε r = 0 := by
  have heq : cutoffProfile ε =ᶠ[𝓝 (r ^ 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hr] with t ht
    exact cutoffProfile_zero ε t ht.le
  simp only [cutoffDerivative, heq.deriv_eq, deriv_const, zero_mul]

private lemma cutoffDerivative_zero_right (ε : ℝ) (hε : 0 < ε) (r : ℝ)
    (hr : (2 * ε) ^ 2 < r ^ 2) : cutoffDerivative ε r = 0 := by
  have heq : cutoffProfile ε =ᶠ[𝓝 (r ^ 2)] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact cutoffProfile_one ε hε t ht.le
  simp only [cutoffDerivative, heq.deriv_eq, deriv_const, zero_mul]

private lemma cutoffDerivative_mass (ε : ℝ) (hε : 0 < ε) :
    (∫ r in Ioo (ε / 2) (3 * ε), cutoffDerivative ε r) = 1 := by
  have hle : ε / 2 ≤ 3 * ε := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hd (r : ℝ) : HasDerivAt (fun t => cutoffProfile ε (t ^ 2)) (cutoffDerivative ε r) r := by
    change HasDerivAt (cutoffProfile ε ∘ fun t : ℝ => t ^ 2) (cutoffDerivative ε r) r
    have h := ((cutoffProfile_smooth ε).differentiable (by norm_num) (r ^ 2)).hasDerivAt
    refine (h.comp r (hasDerivAt_pow 2 r)).congr_deriv ?_
    norm_num [cutoffDerivative]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((cutoffDerivative_continuous ε).intervalIntegrable _ _)]
  rw [cutoffProfile_one ε hε ((3 * ε) ^ 2) (by nlinarith only [sq_nonneg ε]),
    cutoffProfile_zero ε _ (by nlinarith only [sq_nonneg ε]), sub_zero]

private lemma cutoff_shell_limit (G : ℝ → ℝ) (c : ℝ)
    (hG : ContinuousOn G (Ioi (0 : ℝ))) (hlim : Tendsto G (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ε => ∫ r in Ioo (ε / 2) (3 * ε), cutoffDerivative ε r * G r)
      (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨u, hu, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp hlim (δ / 2) (half_pos hδ))
  have hu' : 0 < u := hu
  filter_upwards [Ioo_mem_nhdsGT (show 0 < u / 3 by positivity)] with ε hε
  let J := Ioo (ε / 2) (3 * ε)
  have hsub : Icc (ε / 2) (3 * ε) ⊆ Ioi (0 : ℝ) := fun _ hr =>
    (half_pos hε.1).trans_le hr.1
  have hq : IntegrableOn (cutoffDerivative ε) J :=
    ((cutoffDerivative_continuous ε).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hqG : IntegrableOn (fun r => cutoffDerivative ε r * G r) J :=
    (((cutoffDerivative_continuous ε).continuousOn.mul (hG.mono hsub)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmass : (∫ r in J, cutoffDerivative ε r) = 1 := cutoffDerivative_mass ε hε.1
  have heq : (∫ r in J, cutoffDerivative ε r * G r) - c =
      ∫ r in J, cutoffDerivative ε r * (G r - c) := by
    simp_rw [mul_sub]
    rw [integral_sub hqG (hq.mul_const c), integral_mul_const, hmass, one_mul]
  change dist (∫ r in J, cutoffDerivative ε r * G r) c < δ
  rw [Real.dist_eq, heq, ← Real.norm_eq_abs]
  have hB : ∀ᵐ r ∂volume.restrict J,
      ‖cutoffDerivative ε r * (G r - c)‖ ≤ (δ / 2) * cutoffDerivative ε r := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J)] with r hr
    have hp : 0 < r := (half_pos hε.1).trans hr.1
    have hrU : r < u := hr.2.trans (by linarith only [hε.2])
    have hclose := hsmall ⟨hp, hrU⟩
    change dist (G r) c < δ / 2 at hclose
    have hq0 := cutoffDerivative_nonneg ε r hp.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0, mul_comm]
    rw [Real.dist_eq] at hclose
    exact mul_le_mul_of_nonneg_right hclose.le hq0
  refine (norm_integral_le_of_norm_le (hq.const_mul (δ / 2)) hB).trans_lt ?_
  rw [integral_const_mul, hmass, mul_one]
  exact half_lt_self hδ

private lemma cutoffField_gradient (ε : ℝ) (x : E₃) (j : Fin 3) :
    fderiv ℝ (cutoffField ε) x (e₃ j) = deriv (cutoffProfile ε) (‖x‖ ^ 2) * (2 * x j) := by
  have hf := ((cutoffProfile_smooth ε).differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt
  have h := hf.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show fderiv ℝ (cutoffField ε) x = _ from h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial]
  ring

private lemma stress_cutoff_radial (μ lam ν ε : ℝ) (F : Fin 3 → ℝ) (x : E₃) (i : Fin 3) :
    (∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ (cutoffField ε) x (e₃ j)) =
      cutoffDerivative ε ‖x‖ * kelvinRadialTraction μ lam ν F x i := by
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
  change _ = (deriv (cutoffProfile ε) (‖x‖ ^ 2) * (2 * ‖x‖)) *
    (kelvinFrechetStress μ lam ν F x i j * (‖x‖⁻¹ • x) j)
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne']

private lemma cutoffDerivative_zero_off_shell (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr : 0 ≤ r) (hout : r ∉ Ioo (ε / 2) (3 * ε)) :
    cutoffDerivative ε r = 0 := by
  have hcases : r ≤ ε / 2 ∨ 3 * ε ≤ r := by
    simpa only [mem_Ioo, not_and_or, not_lt] using hout
  rcases hcases with hleft | hright
  · exact cutoffDerivative_zero_left ε r
      (sq_lt_sq' (by linarith) (hleft.trans_lt (half_lt_self hε)))
  · exact cutoffDerivative_zero_right ε hε r
      (sq_lt_sq' (by linarith) ((show 2 * ε < 3 * ε by linarith).trans_le hright))

/-- Pairing the actual Kelvin stress row against the gradient of a compactly
supported C¹ test gives the positive force applied to the test at the pole. -/
theorem kelvin_frechet_stress_point_source (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcompact : HasCompactSupport φ) (i : Fin 3) :
    Integrable (fun x : E₃ => ∑ j, kelvinFrechetStress μ lam ν F x i j *
      fderiv ℝ φ x (e₃ j)) ∧
      (∫ x : E₃, ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) =
        F i * φ 0 := by
  let σ (x : E₃) (j : Fin 3) := kelvinFrechetStress μ lam ν F x i j
  let G (x : E₃) := ∑ j, σ x j * fderiv ℝ φ x (e₃ j)
  let W (r : ℝ) := kelvinWeightedSurfaceFlux μ lam ν r F φ i
  let R (ε : ℝ) := ∫ r in Ioo (ε / 2) (3 * ε), cutoffDerivative ε r * W r
  have hdφ : Continuous (fderiv ℝ φ) := (hφ.fderiv_right (m := 0) (by norm_num)).continuous
  have hG : Integrable G := integrable_finsetSum _ fun j _ =>
    stress_mul_integrable μ lam ν F hμ hν i j _ (hdφ.clm_apply continuous_const)
      (hcompact.fderiv_apply ℝ (e₃ j))
  refine ⟨hG, ?_⟩
  have hbulk_integrable (ε : ℝ) : Integrable (fun x => cutoffField ε x * G x) :=
    hG.bdd_mul (cutoffField_smooth ε).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutoffField_bounds ε x).1]
        exact (cutoffField_bounds ε x).2)
  have hbalance (ε : ℝ) (hε : 0 < ε) : (∫ x : E₃, cutoffField ε x * G x) + R ε = 0 := by
    let C := cutoffField ε
    let q := cutoffDerivative ε
    let ψ := fun x : E₃ => φ x * C x
    let T := fun x : E₃ => q ‖x‖ * kelvinRadialTraction μ lam ν F x i * φ x
    have hC : ContDiff ℝ 1 C := (cutoffField_smooth ε).of_le (by norm_num)
    have hψ : ContDiff ℝ 1 ψ := hφ.mul hC
    have hcompactψ : HasCompactSupport ψ := hcompact.mul_right
    have hCt : ∀ᶠ x in 𝓝 (0 : E₃), C x = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E₃) hε] with x hx
      have hr : ‖x‖ < ε := by simpa only [mem_ball, dist_zero_right] using hx
      exact cutoffProfile_zero ε (‖x‖ ^ 2) ((sq_lt_sq' (by linarith [norm_nonneg x]) hr).le)
    have hawayψ : (0 : E₃) ∉ tsupport ψ := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [hCt] with x hx
      change φ x * C x = (0 : ℝ)
      rw [hx, mul_zero]
    have hdC : Continuous (fderiv ℝ C) := (hC.fderiv_right (m := 0) (by norm_num)).continuous
    have hT (x : E₃) : (∑ j, σ x j * (φ x * fderiv ℝ C x (e₃ j))) = T x := by
      calc
        _ = (∑ j, σ x j * fderiv ℝ C x (e₃ j)) * φ x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [stress_cutoff_radial μ lam ν ε F x i]
    have hintT : Integrable T := by
      rw [← funext hT]
      exact integrable_finsetSum _ fun j _ =>
        stress_mul_integrable μ lam ν F hμ hν i j _
          (hφ.continuous.mul (hdC.clm_apply continuous_const)) hcompact.mul_right
    have hψderiv (x : E₃) : (∑ j, σ x j * fderiv ℝ ψ x (e₃ j)) = C x * G x + T x := by
      have hd : fderiv ℝ ψ x = φ x • fderiv ℝ C x + C x • fderiv ℝ φ x :=
        fderiv_fun_mul (hφ.differentiable (by norm_num) x) (hC.differentiable (by norm_num) x)
      simp only [hd, add_apply, smul_apply, smul_eq_mul]
      change _ = C x * (∑ j, σ x j * fderiv ℝ φ x (e₃ j)) + T x
      rw [← hT, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 := kelvin_punctured_stress_weak_balance μ lam ν F hLam ψ hψ hcompactψ hawayψ i
    change (∫ x, ∑ j, σ x j * fderiv ℝ ψ x (e₃ j)) = 0 at h0
    simp_rw [hψderiv] at h0
    rw [integral_add (hbulk_integrable ε) hintT] at h0
    let J := (fun x : E₃ => ‖x‖) ⁻¹' Ioo (ε / 2) (3 * ε)
    have hJ : MeasurableSet J := measurable_norm measurableSet_Ioo
    have hT_eq : (∫ x, T x) = ∫ x in J, T x := by
      rw [← integral_indicator hJ]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ J
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hz := cutoffDerivative_zero_off_shell ε hε ‖x‖ (norm_nonneg _) hx
        simp only [T, q, hz, zero_mul]
    rw [hT_eq, kelvin_annular_weighted_traction μ lam ν (ε / 2) (3 * ε) F
      hμ hν (half_pos hε) (by linarith) hLam q (cutoffDerivative_continuous ε)
      φ hφ.continuous i] at h0
    exact h0
  have hbulk_lim : Tendsto (fun ε => ∫ x : E₃, cutoffField ε x * G x)
      (𝓝[>] 0) (𝓝 (∫ x : E₃, G x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖G x‖)
    · exact Eventually.of_forall fun ε => (hbulk_integrable ε).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoffField_bounds ε x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoffField_bounds ε x).2
    · exact hG.norm
    · filter_upwards [nonzero_ae] with x hx
      have hr := norm_pos_iff.mpr hx
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε hε
      have hnorm : (2 * ε) ^ 2 ≤ ‖x‖ ^ 2 := le_of_lt
        (sq_lt_sq' (by linarith only [hε.1, hr]) (by linarith only [hε.2]))
      simp only [cutoffField, cutoffProfile_one ε hε.1 _ hnorm, one_mul]
  have hRlim : Tendsto R (𝓝[>] 0) (𝓝 (-F i * φ 0)) :=
    cutoff_shell_limit W _ (continuous_weighted_flux_on_pos μ lam ν F hμ hν φ hφ.continuous i)
      (kelvin_weighted_surface_flux_tendsto μ lam ν F hμ hν hLam φ hφ.continuous i)
  have hsum := hbulk_lim.add hRlim
  have hz : (fun ε => (∫ x : E₃, cutoffField ε x * G x) + R ε) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hbalance ε hε
  have h := tendsto_nhds_unique hsum (tendsto_const_nhds.congr' hz.symm)
  change (∫ x : E₃, G x) + (-F i * φ 0) = (0 : ℝ) at h
  linarith only [h]

end Coelestis.Elasticity
