import LiebThirring.Electrostatics.SlicingDivergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# EL-18 · Compact exterior divergence in Euclidean three-space

For a compactly supported C¹ vector field outside a sphere of positive
radius, the integral of its divergence is the inward-oriented flux. An
ambient cutoff, native polar disintegration, and dominated convergence
give the sphere area factor and the boundary term.
-/

set_option autoImplicit false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : E) 1

private noncomputable def ν : Measure S := (volume : Measure E).toSphere

private instance sphereAngleFinite : IsFiniteMeasure ν := by unfold ν; infer_instance

private theorem unit_norm (n : S) : ‖(n : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private noncomputable def profileDerivative (s : ℝ) : ℝ := deriv Real.smoothTransition s

private theorem profileDerivative_continuous : Continuous profileDerivative := by
  change Continuous (deriv Real.smoothTransition)
  exact (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one

private theorem profileDerivative_of_lt_zero {s : ℝ} (hs : s < 0) :
    profileDerivative s = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 s] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  simpa [profileDerivative] using he.deriv_eq

private theorem profileDerivative_of_one_lt {s : ℝ} (hs : 1 < s) :
    profileDerivative s = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 s] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  simpa [profileDerivative] using he.deriv_eq

private theorem profileDerivative_integral :
    (∫ s in Icc (0 : ℝ) 1, profileDerivative s) = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd := intervalIntegral.integral_deriv_eq_sub' Real.smoothTransition
    (a := (0 : ℝ)) (b := 1) (f' := profileDerivative) rfl
    (fun x _ => (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x)
    profileDerivative_continuous.continuousOn
  simpa using hd

private noncomputable def cutoff (c : E) (R ε : ℝ) (x : E) : ℝ :=
  Real.smoothTransition (ε⁻¹ * (‖x - c‖ - R))

private theorem cutoff_near_center {c : E} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    cutoff c R ε =ᶠ[𝓝 c] (fun _ => (0 : ℝ)) := by
  have hh : c ∈ {x : E | ‖x - c‖ < R} := by simpa using hR
  have hopen : IsOpen {x : E | ‖x - c‖ < R} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [hopen.mem_nhds hh] with x hx
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) (sub_nonpos.mpr hx.le))

private theorem cutoff_contDiff (c : E) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ 1 (cutoff c R ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = c
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (cutoff_near_center hR hε)
  · have hn : ContDiffAt ℝ 1 (fun z : E => ‖z - c‖) x :=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const)
    exact (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp x
      (contDiffAt_const.mul (hn.sub contDiffAt_const))

private theorem cutoff_derivative (c : E) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (x w : E) :
    fderiv ℝ (cutoff c R ε) x w =
      ε⁻¹ * profileDerivative (ε⁻¹ * (‖x - c‖ - R)) *
        ⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ := by
  by_cases hx : x = c
  · subst x
    rw [(cutoff_near_center (c := c) hR hε).fderiv_eq, fderiv_fun_const]
    simp
  · have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    have hr := ((hasFDerivAt_id x).sub_const c).norm_sq.sqrt (pow_ne_zero 2 hn)
    have hr' : HasFDerivAt (fun z : E => ‖z - c‖)
        ((1 / (2 * ‖x - c‖)) • (2 • ((innerSL ℝ (x - c)).comp (.id ℝ E)))) x := by
      simpa only [Function.comp_apply, Pi.pow_apply, id_eq, Real.sqrt_sq (norm_nonneg _)] using hr
    have hp := (hr'.sub_const R).const_smul ε⁻¹
    have hρ := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (ε⁻¹ * (‖x - c‖ - R))).hasDerivAt
    have hD := (hρ.comp_hasFDerivAt_of_eq x hp rfl).fderiv
    change fderiv ℝ (cutoff c R ε) x = _ at hD
    rw [hD, real_inner_smul_right]
    simp only [profileDerivative, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm (x - c) w]
    field_simp [hn] <;> ring

private noncomputable def polarWeight (c : E) (J : E → E) (n : S) (r : ℝ) : ℝ :=
  r ^ 2 * ⟪J (c + r • n.val), n.val⟫_ℝ

private theorem polarWeight_continuous (c : E) {J : E → E} (hJ : Continuous J) :
    Continuous (fun z : S × ℝ => polarWeight c J z.1 z.2) := by
  unfold polarWeight
  fun_prop

private theorem polar_integral (c : E) {f : E → ℝ} (hf : Integrable f) :
    (∫ x, f x) =
      ∫ n : S, ∫ r in Ioi (0 : ℝ), r ^ 2 * f (c + r • n.val) ∂volume ∂ν := by
  let f₀ : E → ℝ := fun x => f (c + x)
  have hf₀ : Integrable f₀ := by
    simpa [f₀, add_comm] using hf.comp_add_right c
  have hshift : (∫ x, f x) = ∫ x, f₀ x := by
    simpa [f₀, add_comm] using
      (integral_add_right_eq_self (μ := volume) f c).symm
  let Q := ({(0 : E)}ᶜ : Set E)
  let p := homeomorphUnitSphereProd E
  let g : S × Ioi (0 : ℝ) → ℝ := fun z => f₀ (p.symm z).val
  have hQ : MeasurableSet Q := (measurableSet_singleton _).compl
  have hQInt : Integrable (fun x : Q => f₀ x.val) ((volume : Measure E).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hQ).1 hf₀.integrableOn
  have hp : MeasurePreserving p ((volume : Measure E).comap Subtype.val)
      (ν.prod (Measure.volumeIoiPow 2)) := by
    simpa [p, ν, finrank_euclideanSpace_fin] using
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hInt : Integrable g (ν.prod (Measure.volumeIoiPow 2)) := by
    apply (hp.integrable_comp_emb p.measurableEmbedding).1
    simpa [g, Function.comp_def] using hQInt
  calc
    (∫ x, f x) = ∫ x : Q, f₀ x.val ∂(volume : Measure E).comap Subtype.val := by
      rw [hshift, integral_subtype_comap hQ f₀, show (volume : Measure E).restrict Q = volume by
        exact restrict_compl_singleton (μ := (volume : Measure E)) (0 : E)]
    _ = ∫ z, g z ∂ν.prod (Measure.volumeIoiPow 2) := by
      simpa [g, Function.comp_def] using hp.integral_comp p.measurableEmbedding g
    _ = _ := by
      rw [integral_prod g hInt]
      apply integral_congr_ae
      filter_upwards with n
      simp only [g, p, f₀, homeomorphUnitSphereProd_symm_apply_coe, Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · rw [integral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
          (fun r : ℝ => (r ^ 2).toNNReal • f (c + r • n.val))]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        simp [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r)]
      · exact (measurable_subtypeVal.pow_const _).real_toNNReal

private theorem shell_rescale (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (A : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), ε⁻¹ * profileDerivative (ε⁻¹ * (r - R)) * A r) =
      ∫ s in Icc (0 : ℝ) 1, profileDerivative s * A (R + ε * s) := by
  let B : ℝ → ℝ := fun r => profileDerivative (ε⁻¹ * (r - R)) * A r
  have hB : Function.support B ⊆ Icc R (R + ε) := by
    intro r hr
    constructor
    · exact le_of_not_gt fun h => hr (by
        change profileDerivative (ε⁻¹ * (r - R)) * A r = 0
        rw [profileDerivative_of_lt_zero (mul_neg_of_pos_of_neg (inv_pos.mpr hε) (sub_neg.mpr h)),
          zero_mul])
    · exact le_of_not_gt fun h => hr (by
        change profileDerivative (ε⁻¹ * (r - R)) * A r = 0
        have harg : 1 < ε⁻¹ * (r - R) := by
          rw [← div_eq_inv_mul, lt_div_iff₀ hε]
          linarith
        rw [profileDerivative_of_one_lt harg, zero_mul])
  have hBI : Function.support B ⊆ Ioi (0 : ℝ) := fun r hr => hR.trans_le (hB hr).1
  have hI : (∫ r in Ioi (0 : ℝ), B r) = ∫ r in R..R+ε, B r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ioi, indicator_eq_self.2 hBI,
      ← integral_indicator measurableSet_Icc, indicator_eq_self.2 hB]
  calc
    _ = ε⁻¹ * (∫ r in Ioi (0 : ℝ), B r) := by
      simp only [mul_assoc, integral_const_mul, B]
    _ = ∫ s in (0 : ℝ)..1, B (R + ε * s) := by
      rw [hI, intervalIntegral.integral_comp_add_mul B hε.ne' R]
      simp [smul_eq_mul]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      have he : ε⁻¹ * ((R + ε * s) - R) = s := by
        field_simp [hε.ne'] <;> ring
      simp only [B, he]

private theorem shell_integral (c : E) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (J : E → E) (hJ : Continuous J) (hJc : HasCompactSupport J) :
    (∫ x, fderiv ℝ (cutoff c R ε) x (J x)) =
      ∫ n : S, ∫ s in Icc (0 : ℝ) 1,
        profileDerivative s * polarWeight c J n (R + ε * s) ∂volume ∂ν := by
  let f : E → ℝ := fun x => fderiv ℝ (cutoff c R ε) x (J x)
  have hfc : Continuous f := ((cutoff_contDiff c hR hε).continuous_fderiv (by norm_num)).clm_apply hJ
  have hfcs : HasCompactSupport f := hJc.mono (fun x hx hz => hx (by simp [f, hz]))
  rw [show (∫ x, fderiv ℝ (cutoff c R ε) x (J x)) = ∫ x, f x from rfl,
    polar_integral c (hfc.integrable_of_hasCompactSupport hfcs)]
  apply integral_congr_ae
  filter_upwards with n
  rw [← shell_rescale R ε hR hε (polarWeight c J n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hr
  have hx : c + r • n.val - c = r • n.val := by abel
  have hnorm : ‖c + r • n.val - c‖ = r := by
    rw [hx, norm_smul, Real.norm_of_nonneg hr0.le, unit_norm, mul_one]
  have hdir : r⁻¹ • (c + r • n.val - c) = n.val := by
    rw [hx, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  change r ^ 2 * fderiv ℝ (cutoff c R ε) (c + r • n.val) (J (c + r • n.val)) =
    ε⁻¹ * profileDerivative (ε⁻¹ * (r - R)) * polarWeight c J n r
  rw [cutoff_derivative c hR hε, hnorm, hdir]
  simp only [polarWeight]
  ring

private noncomputable def εSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem εSeq_pos (k : ℕ) : 0 < εSeq k := by unfold εSeq; positivity

private theorem εSeq_le_one (k : ℕ) : εSeq k ≤ 1 := by
  unfold εSeq
  rw [div_le_iff₀ (by positivity)]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private theorem εSeq_tendsto : Tendsto εSeq atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ))
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem polarWeight_bounded (c : E) (R : ℝ) {J : E → E} (hJ : Continuous J) :
    ∃ M : ℝ, ∀ z : S × ℝ, z.2 ∈ Icc R (R + 1) → ‖polarWeight c J z.1 z.2‖ ≤ M := by
  let rectangle : Set (S × ℝ) := univ ×ˢ Icc R (R + 1)
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcompact : IsCompact rectangle := isCompact_univ.prod isCompact_Icc
  have hcontinuous : ContinuousOn (fun z : S × ℝ => ‖polarWeight c J z.1 z.2‖) rectangle :=
    (polarWeight_continuous c hJ).norm.continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hcontinuous
  exact ⟨M, fun z hz => hM ⟨z, ⟨mem_univ _, hz⟩, rfl⟩⟩

private theorem profileDerivative_bounded :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖profileDerivative s‖ ≤ M := by
  have hcompact : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hnorm : ContinuousOn (fun s : ℝ => ‖profileDerivative s‖) (Icc 0 1) :=
    profileDerivative_continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hnorm
  exact ⟨M, fun s hs => hM ⟨s, hs, rfl⟩⟩

private noncomputable def shellKernel (c : E) (R : ℝ) (J : E → E)
    (z : ℝ × (S × ℝ)) : ℝ :=
  profileDerivative z.2.2 * polarWeight c J z.2.1 (R + z.1 * z.2.2)

private theorem shellKernel_continuous (c : E) (R : ℝ) {J : E → E} (hJ : Continuous J) :
    Continuous (shellKernel c R J) := by
  let radius : ℝ × (S × ℝ) → ℝ := fun z => R + z.1 * z.2.2
  let coords : ℝ × (S × ℝ) → S × ℝ := fun z => (z.2.1, radius z)
  let weight : S × ℝ → ℝ := fun z => polarWeight c J z.1 z.2
  have ht : Continuous (fun z : ℝ × (S × ℝ) => z.1) := continuous_fst
  have hs : Continuous (fun z : ℝ × (S × ℝ) => z.2.2) := continuous_snd.comp continuous_snd
  have hn : Continuous (fun z : ℝ × (S × ℝ) => z.2.1) := continuous_fst.comp continuous_snd
  have hradius : Continuous radius := continuous_const.add (ht.mul hs)
  have hcoords : Continuous coords := hn.prodMk hradius
  have hweight : Continuous weight := polarWeight_continuous c hJ
  have hprofile : Continuous (profileDerivative ∘ (fun z : ℝ × (S × ℝ) => z.2.2)) :=
    profileDerivative_continuous.comp hs
  change Continuous ((profileDerivative ∘ (fun z : ℝ × (S × ℝ) => z.2.2)) * (weight ∘ coords))
  exact hprofile.mul (hweight.comp hcoords)

set_option maxHeartbeats 400000 in
private theorem shell_tendsto (c : E) (R : ℝ) {J : E → E} (hJ : Continuous J) :
    Tendsto (fun k : ℕ => ∫ n : S, ∫ s in Icc (0 : ℝ) 1,
      profileDerivative s * polarWeight c J n (R + εSeq k * s) ∂volume ∂ν) atTop
      (𝓝 (∫ n : S, polarWeight c J n R ∂ν)) := by
  let I : Set ℝ := Icc 0 1
  let radialMeasure : Measure ℝ := volume.restrict I
  let m : Measure (S × ℝ) := ν.prod radialMeasure
  haveI : IsFiniteMeasure radialMeasure := ⟨by
    change (volume : Measure ℝ).restrict I univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  haveI : IsFiniteMeasure m := by unfold m; infer_instance
  let K (t : ℝ) (z : S × ℝ) := shellKernel c R J (t, z)
  have hKernel : Continuous (shellKernel c R J) := shellKernel_continuous c R hJ
  have hKc (t : ℝ) : Continuous (K t) := by
    have hfiber : Continuous (fun z : S × ℝ => (t, z)) := Continuous.prodMk_right t
    exact hKernel.comp hfiber
  obtain ⟨MA, hMA⟩ := polarWeight_bounded c R hJ
  obtain ⟨MD, hMD⟩ := profileDerivative_bounded
  let C := max MD 0 * max MA 0
  have hconst : Integrable (fun _ : S × ℝ => C) m := integrable_const C
  have hrad : ∀ᵐ z ∂m, z.2 ∈ I := by
    change ∀ᵐ z ∂ν.prod radialMeasure, z ∈ (Prod.snd ⁻¹' I)
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.preimage measurable_snd)).2
    exact Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Icc)
  have hbound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      ∀ᵐ z ∂m, ‖K t z‖ ≤ C := by
    filter_upwards [hrad] with z hz
    have hz₀ : 0 ≤ z.2 := hz.1
    have hz₁ : z.2 ≤ 1 := hz.2
    have htz : t * z.2 ≤ 1 := (mul_le_mul_of_nonneg_left hz₁ ht0).trans (by simpa using ht1)
    have hmem : R + t * z.2 ∈ Icc R (R + 1) :=
      ⟨le_add_of_nonneg_right (mul_nonneg ht0 hz₀), add_le_add (le_refl R) htz⟩
    have hbdD : ‖profileDerivative z.2‖ ≤ max MD 0 :=
      (hMD z.2 hz).trans (le_max_left _ _)
    have hbdA : ‖polarWeight c J z.1 (R + t * z.2)‖ ≤ max MA 0 :=
      (hMA (z.1, R + t * z.2) hmem).trans (le_max_left _ _)
    change ‖profileDerivative z.2 * polarWeight c J z.1 (R + t * z.2)‖ ≤ C
    rw [norm_mul]
    exact mul_le_mul hbdD hbdA (norm_nonneg _) (le_max_right _ _)
  have hInt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Integrable (K t) m :=
    hconst.mono' (hKc t).aestronglyMeasurable (hbound ht0 ht1)
  have hlim : ∀ᵐ z ∂m, Tendsto (fun k : ℕ => K (εSeq k) z) atTop (𝓝 (K 0 z)) := by
    filter_upwards with z
    have hfiber : Continuous (fun t : ℝ => (t, z)) := Continuous.prodMk_left z
    have hcont : Continuous (fun t : ℝ => K t z) := hKernel.comp hfiber
    exact hcont.continuousAt.tendsto.comp εSeq_tendsto
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := m) (F := fun k : ℕ => K (εSeq k)) (f := K 0) (fun _ => C)
    (fun k => (hKc (εSeq k)).aestronglyMeasurable) hconst
    (fun k => hbound (εSeq_pos k).le (εSeq_le_one k)) hlim
  have hProd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      (∫ z, K t z ∂m) = ∫ n : S, ∫ s in I, K t (n, s) ∂volume ∂ν :=
    integral_prod (K t) (hInt ht0 ht1)
  have hLimit : (∫ z, K 0 z ∂m) = ∫ n : S, polarWeight c J n R ∂ν := by
    rw [hProd le_rfl zero_le_one]
    apply integral_congr_ae
    filter_upwards with n
    change (∫ s in I, profileDerivative s * polarWeight c J n (R + 0 * s)) = _
    rw [show (fun s : ℝ => profileDerivative s * polarWeight c J n (R + 0 * s)) =
      (fun s => profileDerivative s * polarWeight c J n R) by funext s; simp,
      integral_mul_const, show (∫ s in I, profileDerivative s) = 1 from profileDerivative_integral,
      one_mul]
  rw [hLimit] at hDCT
  refine hDCT.congr' (Eventually.of_forall (fun k => ?_))
  exact hProd (εSeq_pos k).le (εSeq_le_one k)

private theorem cutoff_divergence_pair (c : E) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (J : E → E) (hJ : ContDiff ℝ 1 J) (hJc : HasCompactSupport J)
    (hL : Integrable (fun x => cutoff c R ε x * LiebThirring.positionDivergence J x)
      (volume : Measure E)) :
    (∫ x, cutoff c R ε x * LiebThirring.positionDivergence J x) =
      -(∫ x, fderiv ℝ (cutoff c R ε) x (J x)) := by
  let χ : E → ℝ := cutoff c R ε
  let G : E → ℝ := fun x => fderiv ℝ χ x (J x)
  let Jcut : E → E := fun x => χ x • J x
  have hχ : ContDiff ℝ 1 χ := cutoff_contDiff c hR hε
  have hGcont : Continuous G := (hχ.continuous_fderiv (by norm_num)).clm_apply hJ.continuous
  have hGc : HasCompactSupport G := hJc.mono (fun x hx hz => hx (by simp [G, hz]))
  have hG : Integrable G (volume : Measure E) := hGcont.integrable_of_hasCompactSupport hGc
  have hχD : Integrable (fun x => χ x * LiebThirring.positionDivergence J x) := hL
  have hJcutDiff : ContDiff ℝ 1 Jcut := by
    change ContDiff ℝ 1 (χ • J)
    exact hχ.smul hJ
  have hJcutSupp : HasCompactSupport Jcut := by
    change HasCompactSupport (χ • J)
    exact hJc.smul_left
  have hDiv (x : E) : LiebThirring.positionDivergence Jcut x =
      χ x * LiebThirring.positionDivergence J x + G x :=
    LiebThirring.positionDivergence_smul χ J x
      (hχ.differentiable one_ne_zero x) (hJ.differentiable one_ne_zero x)
  have hzero : (∫ x, LiebThirring.positionDivergence Jcut x) = 0 :=
    LiebThirring.integral_positionDivergence_eq_zero Jcut hJcutDiff hJcutSupp
  simp_rw [hDiv] at hzero
  rw [integral_add hχD hG, add_eq_zero_iff_eq_neg] at hzero
  exact hzero

/-- Exterior divergence for a C¹ compactly supported vector field. The area
factor is native Euclidean `R² d(volume.toSphere)` in the physical chart.
The minus sign points into the excised ball. -/
theorem compact_exterior_divergence (c : E) {R : ℝ} (hR : 0 < R) (J : E → E)
    (hJ : ContDiff ℝ 1 J) (hJc : HasCompactSupport J) :
    (∫ x in {x : E | R < dist x c}, LiebThirring.positionDivergence J x) =
      -(∫ n : S, R ^ 2 * ⟪J (c + R • n.val), n.val⟫_ℝ
        ∂(volume : Measure E).toSphere) := by
  let D : E → ℝ := LiebThirring.positionDivergence J
  let L (k : ℕ) (x : E) := cutoff c R (εSeq k) x * D x
  let H : Set E := {x | R < dist x c}
  have hD : Integrable D := LiebThirring.integrable_positionDivergence J hJ hJc
  have hH : MeasurableSet H := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hχ (k : ℕ) : ContDiff ℝ 1 (cutoff c R (εSeq k)) :=
    cutoff_contDiff c hR (εSeq_pos k)
  have hLm (k : ℕ) : AEStronglyMeasurable (L k) :=
    (hχ k).continuous.aestronglyMeasurable.mul hD.aestronglyMeasurable
  have hdom (k : ℕ) (x : E) : ‖L k x‖ ≤ ‖D x‖ := by
    have hc0 : 0 ≤ cutoff c R (εSeq k) x := Real.smoothTransition.nonneg _
    have hc1 : cutoff c R (εSeq k) x ≤ 1 := Real.smoothTransition.le_one _
    change ‖cutoff c R (εSeq k) x * D x‖ ≤ ‖D x‖
    rw [norm_mul, Real.norm_of_nonneg hc0]
    simpa using mul_le_mul_of_nonneg_right hc1 (norm_nonneg (D x))
  have hLL (k : ℕ) : Integrable (L k) :=
    hD.norm.mono' (hLm k) (Eventually.of_forall (hdom k))
  have hpt (x : E) : Tendsto (fun k : ℕ => L k x) atTop (𝓝 (H.indicator D x)) := by
    by_cases hx : x ∈ H
    · have hx' : R < ‖x - c‖ := by simpa [H, dist_eq_norm] using hx
      have hev : ∀ᶠ k in atTop, εSeq k < ‖x - c‖ - R :=
        εSeq_tendsto.eventually (Iio_mem_nhds (sub_pos.mpr hx'))
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have harg : 1 ≤ (εSeq k)⁻¹ * (‖x - c‖ - R) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (εSeq_pos k)]
        simpa using hk.le
      simp [L, cutoff, Real.smoothTransition.one_of_one_le harg]
    · have hx' : ‖x - c‖ ≤ R := by simpa [H, dist_eq_norm, not_lt] using hx
      rw [indicator_of_notMem hx]
      have he : (fun k : ℕ => L k x) = 0 := by
        funext k
        have harg : (εSeq k)⁻¹ * (‖x - c‖ - R) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (εSeq_pos k).le) (sub_nonpos.mpr hx')
        simp [L, cutoff, Real.smoothTransition.zero_of_nonpos harg]
      rw [he]
      exact tendsto_const_nhds
  have hLeft := tendsto_integral_of_dominated_convergence (F := L) (f := H.indicator D)
    (fun x => ‖D x‖) hLm hD.norm (fun k => Eventually.of_forall (hdom k))
    (Eventually.of_forall hpt)
  rw [integral_indicator hH] at hLeft
  have hEq (k : ℕ) : (∫ x, L k x) =
      -(∫ n : S, ∫ s in Icc (0 : ℝ) 1,
        profileDerivative s * polarWeight c J n (R + εSeq k * s) ∂volume ∂ν) := by
    calc
      (∫ x, L k x) = -(∫ x, fderiv ℝ (cutoff c R (εSeq k)) x (J x)) :=
        cutoff_divergence_pair c hR (εSeq_pos k) J hJ hJc (hLL k)
      _ = _ := congrArg Neg.neg (shell_integral c hR (εSeq_pos k) J hJ.continuous hJc)
  have hRight : Tendsto (fun k : ℕ => ∫ x, L k x) atTop
      (𝓝 (-(∫ n : S, polarWeight c J n R ∂ν))) :=
    (shell_tendsto c R hJ.continuous).neg.congr' (Eventually.of_forall (fun k => (hEq k).symm))
  exact tendsto_nhds_unique hLeft hRight

end Coelestis.Electromagnetism
