import Coelestis.Elasticity.KelvinWeightedSurfaceTraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EA-21 · Annular Kelvin traction and radial test work

Consider an annulus 0 < a < ‖x‖ < b in three-dimensional Euclidean space.
The quantity integrated in the bulk is the Kelvin Lamé traction contracted
with the outward radial normal, multiplied by a scalar test and a radial weight.
The polar decomposition of Lebesgue measure turns it into the radius integral
of the same weighted sphere flux. For a radial derivative weight, the exact
constant-test resultant reduces this integral to the difference of endpoint
values of the radial test.

This identity concerns contraction with the radial normal. The annular
integration-by-parts formula against an arbitrary test gradient is a separate
statement.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

/-- The Kelvin traction component at a point contracted with the outward radial normal. -/
noncomputable def kelvinRadialTraction (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (x : E₃) (i : Fin 3) : ℝ :=
  kelvinSphereTraction μ lam ν ‖x‖ F (fun j => (‖x‖⁻¹ • x) j) i

local notation "R₊" => Ioi (0 : ℝ)

private lemma continuous_polar_traction (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (i : Fin 3) :
    Continuous (fun p : S₂ × R₊ =>
      kelvinSphereTraction μ lam ν p.2.val F (fun j => p.1.val j) i) := by
  let f (p : S₂ × R₊) : ℝ :=
    (μ * (4 * ν - 2) * F i - 6 * μ * ((fun j => p.1.val j) ⬝ᵥ F) * p.1.val i) /
      (16 * Real.pi * μ * (1 - ν) * p.2.val ^ 2)
  have hf : (fun p : S₂ × R₊ =>
      kelvinSphereTraction μ lam ν p.2.val F (fun j => p.1.val j) i) = f := by
    funext p
    have hn : ‖p.1.val‖ = 1 := by
      have hp := p.1.property
      simp only [mem_sphere, dist_zero_right] at hp
      exact hp
    have hsq : ‖p.1.val‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    exact kelvin_sphere_traction_formula μ lam ν p.2.val F _ hμ hν p.2.property hLam hsq i
  rw [hf]
  have hc (j : Fin 3) : Continuous (fun p : S₂ × R₊ => p.1.val j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp
      (continuous_subtypeVal.comp continuous_fst)
  have hd : Continuous (fun p : S₂ × R₊ => (fun j => p.1.val j) ⬝ᵥ F) :=
    continuous_finsetSum _ (fun j _ => (hc j).mul continuous_const)
  have hr : Continuous (fun p : S₂ × R₊ => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hν' : 0 < 1 - ν := by linarith
  exact (continuous_const.sub ((hd.const_mul (6 * μ)).mul (hc i))).div
    ((hr.pow 2).const_mul (16 * Real.pi * μ * (1 - ν))) (fun p => by
      have hp : 0 < p.2.val := p.2.property
      positivity)

private lemma polar_integrableOn (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (H : S₂ × R₊ → ℝ) (hH : Continuous H) :
    Integrable H ((ω₂).prod ((Measure.volumeIoiPow 2).restrict
      ((Subtype.val : R₊ → ℝ) ⁻¹' Ioo a b))) := by
  let J : Set R₊ := (Subtype.val : R₊ → ℝ) ⁻¹' Ioo a b
  let K : Set R₊ := (Subtype.val : R₊ → ℝ) ⁻¹' Icc a b
  let ρ := Measure.volumeIoiPow 2
  have hJ : MeasurableSet J := measurable_subtypeVal measurableSet_Ioo
  have hsubset : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans_le hr.1
  have hK : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hsubset]
    exact isCompact_Icc
  have hS : IsCompact (univ : Set S₂) := by
    let : CompactSpace S₂ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₃) 1)
    exact isCompact_univ
  obtain ⟨M, hM⟩ := ((hS.prod hK).image hH.norm).bddAbove
  have hb : 0 < b := ha.trans hab
  let B : R₊ := ⟨b, hb⟩
  have hρ : ρ J < ⊤ := by
    refine (measure_mono (show J ⊆ Iio B from fun _ hr => hr.2)).trans_lt ?_
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (ρ.restrict J) := ⟨by rw [Measure.restrict_apply_univ]; exact hρ⟩
  refine (integrable_const M).mono' hH.aestronglyMeasurable ?_
  have hprod : (ω₂).prod (ρ.restrict J) = ((ω₂).prod ρ).restrict (univ ×ˢ J) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := ω₂) (ν := ρ) univ J)
  rw [hprod]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hJ)] with p hp
  exact hM ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self hp.2⟩, rfl⟩

private lemma polar_radius_integral (a b : ℝ) (ha : 0 < a)
    (G : ℝ → ℝ) (g : R₊ → ℝ)
    (hG : ∀ r : R₊, r.val ^ 2 * g r = G r.val) :
    (∫ r in (Subtype.val : R₊ → ℝ) ⁻¹' Ioo a b, g r ∂Measure.volumeIoiPow 2) =
      ∫ r in Ioo a b, G r := by
  let J : Set R₊ := (Subtype.val : R₊ → ℝ) ⁻¹' Ioo a b
  have hJ : MeasurableSet J := measurable_subtypeVal measurableSet_Ioo
  let σ := (volume : Measure ℝ).comap (Subtype.val : R₊ → ℝ)
  let f (r : R₊) := ENNReal.ofReal (r.val ^ 2)
  have hf : Measurable f := (measurable_subtypeVal.pow_const 2).ennreal_ofReal
  have hfTop : ∀ᵐ r ∂σ.restrict J, f r < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change (∫ r in J, g r ∂σ.withDensity f) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf hfTop g hJ]
  have hEq (r : R₊) : (f r).toReal • g r = G r.val := by
    change (ENNReal.ofReal (r.val ^ 2)).toReal • g r = G r.val
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, hG]
  simp_rw [hEq]
  rw [← integral_indicator hJ]
  change (∫ r : R₊, (Ioo a b).indicator G r.val ∂(volume : Measure ℝ).comap
    (Subtype.val : R₊ → ℝ)) = _
  rw [integral_subtype_comap measurableSet_Ioi, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hs : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans hr.1
  rw [inter_eq_left.mpr hs]

/-- Polar integration of the radially contracted, weighted Kelvin traction on an annulus. -/
theorem kelvin_annular_weighted_traction (μ lam ν a b : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (q : ℝ → ℝ) (hq : Continuous q) (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b,
      q ‖x‖ * kelvinRadialTraction μ lam ν F x i * φ x) =
      ∫ r in Ioo a b, q r * kelvinWeightedSurfaceFlux μ lam ν r F φ i := by
  let J : Set R₊ := (Subtype.val : R₊ → ℝ) ⁻¹' Ioo a b
  let ρ := Measure.volumeIoiPow 2
  let H (p : S₂ × R₊) := q p.2.val *
    kelvinSphereTraction μ lam ν p.2.val F (fun j => p.1.val j) i *
    φ (p.2.val • p.1.val)
  let K : Set E₃ := (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b
  let B (x : E₃) := q ‖x‖ * kelvinRadialTraction μ lam ν F x i * φ x
  have hJ : MeasurableSet J := measurable_subtypeVal measurableSet_Ioo
  have hK : MeasurableSet K := measurable_norm measurableSet_Ioo
  have hRad : Continuous (fun p : S₂ × R₊ => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hDir : Continuous (fun p : S₂ × R₊ => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hH : Continuous H := ((hq.comp hRad).mul
    (continuous_polar_traction μ lam ν F hμ hν hLam i)).mul (hφ.comp (hRad.smul hDir))
  have hI : Integrable H ((ω₂).prod (ρ.restrict J)) := polar_integrableOn a b ha hab H hH
  have hprod : (ω₂).prod (ρ.restrict J) = ((ω₂).prod ρ).restrict (univ ×ˢ J) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := ω₂) (ν := ρ) univ J)
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E₃)
      ((volume : Measure E₃).comap (Subtype.val : ({0}ᶜ : Set E₃) → E₃)) ((ω₂).prod ρ) := by
    simpa [ρ, finrank_euclideanSpace_fin] using
      (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E₃))
  calc
    (∫ x in K, B x) = ∫ x : ({0}ᶜ : Set E₃), K.indicator B x.val
        ∂(volume : Measure E₃).comap (Subtype.val : ({0}ᶜ : Set E₃) → E₃) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton, integral_indicator hK]
    _ = ∫ p, (univ ×ˢ J).indicator H p ∂(ω₂).prod ρ := by
      rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) ((univ ×ˢ J).indicator H)]
      apply integral_congr_ae
      filter_upwards with x
      have hx : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
      have hpoint : ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val := by
        rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
      by_cases hr : ‖x.val‖ ∈ Ioo a b
      · have hxr : x.val ∈ K := hr
        have hpr : homeomorphUnitSphereProd E₃ x ∈ univ ×ˢ J := by
          simpa only [mem_prod, mem_univ, true_and, J, mem_preimage,
            homeomorphUnitSphereProd_apply_snd_coe] using hr
        simp only [indicator_of_mem hxr, indicator_of_mem hpr, H, B,
          kelvinRadialTraction, homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe, hpoint]
      · have hxr : x.val ∉ K := hr
        have hpr : homeomorphUnitSphereProd E₃ x ∉ univ ×ˢ J := by
          simpa only [mem_prod, mem_univ, true_and, J, mem_preimage,
            homeomorphUnitSphereProd_apply_snd_coe] using hr
        simp only [indicator_of_notMem hxr, indicator_of_notMem hpr]
    _ = ∫ r in J, (∫ n : S₂, H (n, r) ∂ω₂) ∂ρ := by
      rw [integral_indicator (MeasurableSet.univ.prod hJ), ← hprod, integral_prod_symm H hI]
    _ = _ := by
      apply polar_radius_integral a b ha
      intro r
      unfold kelvinWeightedSurfaceFlux
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with n
      dsimp [H]
      ring

/-- The radial test work is the source component times the negative radial endpoint change. -/
theorem kelvin_annular_radial_work (μ lam ν a b : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (ψ q : ℝ → ℝ) (hψ : ContinuousOn ψ (Icc a b)) (hq : Continuous q)
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt ψ (q r) r) (i : Fin 3) :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b,
      q ‖x‖ * kelvinRadialTraction μ lam ν F x i) =
      -F i * (ψ b - ψ a) := by
  have hannulus := kelvin_annular_weighted_traction μ lam ν a b F hμ hν ha hab hLam
    q hq (fun _ => 1) continuous_const i
  simp only [mul_one] at hannulus
  rw [hannulus]
  have hresult (r : ℝ) (hr : r ∈ Ioo a b) :
      kelvinWeightedSurfaceFlux μ lam ν r F (fun _ => 1) i = -F i := by
    simp only [kelvinWeightedSurfaceFlux, mul_one, integral_const_mul]
    exact kelvin_surface_traction_resultant μ lam ν r F hμ hν (ha.trans hr.1) hLam i
  calc
    _ = ∫ r in Ioo a b, (-F i) * q r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [hresult r hr, mul_comm]
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hψ hderiv
          (hq.intervalIntegrable a b)]

end Coelestis.Elasticity
