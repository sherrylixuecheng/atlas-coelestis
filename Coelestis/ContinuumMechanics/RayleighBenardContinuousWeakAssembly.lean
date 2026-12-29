import Coelestis.ContinuumMechanics.RayleighBenardContinuousEquationAssembly
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# FL-20 · Physical horizontal and local-time weak equations

The actual L² layer velocity, temperature and pressure are paired with
horizontal Schwartz functions and individual signed vertical Fourier tests.
The time tests are C¹ on compact positive-time intervals and vanish at both
endpoints. Fourier differentiation, local product-space integrability and
Fubini transfer the Fourier momentum, heat, divergence and pressure
constraints to these physical-space tests. Horizontal tests may also vary
with time, with a time derivative in horizontal L¹. Completion to arbitrary
smooth spacetime tests on the layer and converse weak-to-Fourier uniqueness
are separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle FourierTransform
open scoped BigOperators ENNReal NNReal lp Topology FourierTransform LineDeriv Laplacian
open scoped SchwartzMap RealInnerProductSpace

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

/-- Scalar horizontal physical L² obtained by taking the normalized vertical
Fourier coefficient at each horizontal point. -/
noncomputable def rayleighLayerSlice (j : ℤ) :
    RayleighContinuousLayer →L[ℂ] Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency) :=
  let V := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let B := (AddCircle.fourierBasis (T := (2 : ℝ))).repr
  let E : V →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp B.toLinearIsometry.toContinuousLinearMap
  E.compLpL 2 volume


/-- Horizontal Schwartz tests, combined with a single normalized vertical
Fourier test on the reflected layer. -/
abbrev RayleighHorizontalTest := 𝓢(RayleighHorizontalFrequency, ℂ)

/-- The four adjoint Cartesian Boussinesq operators for a signed vertical
mode, acting on a horizontal test. Coordinates are velocity, temperature,
and pressure in the same order as the actual layer trajectory. -/
noncomputable def rayleighLayerAdjointTests (Pr Ra β : ℝ) (i : Fin 4)
    (φ : RayleighHorizontalTest) : Fin 5 → RayleighHorizontalTest :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := Δ φ - (β ^ 2 : ℂ) • φ
  ![![(Pr : ℂ) • d, 0, 0, 0, ∂_{e 0} φ],
    ![0, (Pr : ℂ) • d, 0, 0, ∂_{e 1} φ],
    ![0, 0, (Pr : ℂ) • d, (Pr * Ra : ℂ) • φ, (-(Complex.I * (β : ℂ))) • φ],
    ![0, 0, φ, d, 0]] i


/-- Pair the actual horizontal field in a signed vertical mode with a
horizontal Schwartz test, using the normalized vertical Fourier basis. -/
noncomputable def rayleighLayerPairing (j : ℤ) (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) : ℂ :=
  ∫ x : RayleighHorizontalFrequency, rayleighLayerSlice j u x * φ x


private theorem weak_ae_uncurry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ)
    (ν : Measure Ω) [SFinite μ] (f : ℝ → Ω → ℂ)
    (hm : ∀ t, AEStronglyMeasurable (f t) ν)
    (hc : ∀ᵐ η ∂ν, Continuous (fun t => f t η)) :
    AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) := by
  classical
  let σ := (stronglyMeasurable_id (α := ℝ)).approx
  let g (n : ℕ) (p : ℝ × Ω) := (hm (σ n p.1)).mk (f (σ n p.1)) p.2
  have hg (n : ℕ) : Measurable (g n) := by
    let w (p : Ω × (σ n).range) := (hm p.2.val).mk (f p.2.val) p.1
    have hw : Measurable w := measurable_from_prod_countable_left
      (fun j => (hm j.val).stronglyMeasurable_mk.measurable)
    have hs : Measurable (fun p : ℝ × Ω =>
        (p.2, (⟨σ n p.1, SimpleFunc.mem_range_self _ _⟩ : (σ n).range))) :=
      measurable_snd.prodMk (((σ n).measurable.comp measurable_fst).subtype_mk)
    exact hw.comp hs
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hg n).aestronglyMeasurable) ?_
  have hs (n : ℕ) : ∀ᵐ η ∂ν, ∀ τ : (σ n).range, (hm τ.val).mk (f τ.val) η = f τ.val η :=
    ae_all_iff.2 (fun τ => (hm τ.val).ae_eq_mk.symm)
  have hs' := ae_all_iff.2 hs
  have hBoth := hc.and hs'
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hBoth] with p hp
  have ht := (hp.1.continuousAt (x := p.1)).tendsto.comp
    ((stronglyMeasurable_id (α := ℝ)).tendsto_approx p.1)
  apply ht.congr'
  exact .of_forall (fun n => (hp.2 n ⟨σ n p.1, SimpleFunc.mem_range_self _ _⟩).symm)

private theorem weak_memLp_product {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ)
    (ν : Measure Ω) [IsFiniteMeasure μ] [SFinite ν]
    (f : ℝ → Ω → ℂ) (u : ℝ → Lp ℂ 2 ν)
    (hRep : ∀ t, f t =ᵐ[ν] u t) (hCont : ∀ᵐ η ∂ν, Continuous (fun t => f t η))
    (C : ℝ) (hC : ∀ t, ‖u t‖ ≤ C) : MemLp (Function.uncurry f) 2 (μ.prod ν) := by
  have hm (t : ℝ) : AEStronglyMeasurable (f t) ν := (Lp.aestronglyMeasurable (u t)).congr (hRep t).symm
  have hM := weak_ae_uncurry μ ν f hm hCont
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hM).2
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_prod _ (hM.eNorm.pow_const (2 : ℝ))]
  have hBound (t : ℝ) : (∫⁻ η, ‖f t η‖ₑ ^ (2 : ℝ) ∂ν) ≤ ENNReal.ofReal C ^ (2 : ℝ) := by
    have hEq : (fun η => ‖f t η‖ₑ ^ (2 : ℝ)) =ᵐ[ν] fun η => ‖u t η‖ₑ ^ (2 : ℝ) :=
      (hRep t).mono fun η hη => congrArg (fun a : ℂ => ‖a‖ₑ ^ (2 : ℝ)) hη
    rw [lintegral_congr_ae hEq]
    have hPow : (∫⁻ η, ‖u t η‖ₑ ^ (2 : ℝ) ∂ν) = ‖u t‖ₑ ^ (2 : ℝ) := by
      rw [Lp.eNorm_def]
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
        (Lp.aestronglyMeasurable (u t))).symm
    rw [hPow, ← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hC t)) (by norm_num)
  refine (lintegral_mono hBound).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (measure_lt_top _ _)

private theorem weak_integrable_product {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SFinite ν] (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → Ω → ℂ) (u : ℝ → Lp ℂ 2 ν)
    (hRep : ∀ t ∈ Set.Icc a b, f t =ᵐ[ν] u t)
    (hCont : ∀ᵐ η ∂ν, ContinuousOn (fun t => f t η) (Set.Icc a b))
    (hU : ContinuousOn u (Set.Icc a b))
    (α : ℝ → ℂ) (hα : ContinuousOn α (Set.Icc a b))
    (g : Ω → ℂ) (hg : MemLp g 2 ν) :
    Integrable (fun p : ℝ × Ω => (α p.1 * f p.1 p.2) * g p.2) ((volume.restrict (Set.Ioc a b)).prod ν) := by
  let μ := volume.restrict (Set.Ioc a b)
  let c (t : ℝ) := max a (min t b)
  have hc (t : ℝ) : c t ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hC : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hFix (t : ℝ) (ht : t ∈ Set.Icc a b) : c t = t := by
    simp [c, min_eq_left ht.2, max_eq_right ht.1]
  let v (t : ℝ) := α t • u t
  let w (t : ℝ) (η : Ω) := α (c t) * f (c t) η
  have hv : ContinuousOn (fun t => ‖v t‖) (Set.Icc a b) := (hα.smul hU).norm
  have hUp := isCompact_Icc.bddAbove_image hv
  obtain ⟨C,hC'⟩ := hUp
  have hW : ∀ᵐ η ∂ν, Continuous (fun t => w t η) := by
    filter_upwards [hCont] with η hη
    exact (hα.comp_continuous hC hc).mul (hη.comp_continuous hC hc)
  have hWV (t : ℝ) : w t =ᵐ[ν] v (c t) := by
    filter_upwards [hRep (c t) (hc t), Lp.coeFn_smul (α (c t)) (u (c t))] with η hη hs
    exact (congrArg (α (c t) * ·) hη).trans hs.symm
  have hLp := weak_memLp_product μ ν w (v ∘ c) hWV hW C
    (fun t => hC' (Set.mem_image_of_mem _ (hc t)))
  have hI := hLp.integrable_mul (hg.comp_snd μ)
  refine hI.congr ?_
  have hT : ∀ᵐ t ∂μ, t ∈ Set.Ioc a b := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hT] with p hp
  change w p.1 p.2 * g p.2 = _
  dsimp only [w]
  rw [hFix p.1 (Set.Ioc_subset_Icc_self hp)]

private theorem rayleigh_horizontal_fourier_natural
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] ℂ) (f : Lp (α := RayleighHorizontalFrequency) E 2) :
    𝓕 (L.compLpL 2 volume f) = L.compLpL 2 volume (𝓕 f) := by
  let V := RayleighHorizontalFrequency
  let φ : Lp (α := V) E 2 →L[ℂ] Lp (α := V) ℂ 2 := L.compLpL 2 volume
  let P (g : Lp (α := V) E 2) : Prop := 𝓕 (φ g) = φ (𝓕 g)
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq (continuous_fourier.comp φ.continuous) (φ.continuous.comp continuous_fourier)
  · intro g
    have hComp (a : 𝓢(V,E)) : φ (a.toLp 2) = (a.postcompCLM L).toLp 2 := by
      apply Lp.ext
      filter_upwards [L.coeFn_compLpL (a.toLp 2 volume), a.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
        (a.postcompCLM L).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with η hη hA hB
      exact hη.trans ((congrArg L hA).trans hB.symm)
    have hNat : 𝓕 (g.postcompCLM L) = (𝓕 g).postcompCLM L := by
      ext η
      simp only [SchwartzMap.fourier_coe, SchwartzMap.postcompCLM_apply, Real.fourier_eq]
      rw [← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff η).2 g.integrable)]
      simp [Circle.smul_def]
    change 𝓕 (φ (g.toLp 2)) = φ (𝓕 (g.toLp 2))
    rw [hComp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, hComp, hNat]


/-- Taking a vertical coefficient commutes with horizontal Plancherel. -/
theorem rayleigh_layer_slice_fourier (j : ℤ) (f : RayleighContinuousLayer) :
    (𝓕 (rayleighLayerSlice j f) : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) =ᵐ[volume] fun η => rayleighLayerCoefficient f η j := by
  let B := (AddCircle.fourierBasis (T := (2 : ℝ))).repr
  let E := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp B.toLinearIsometry.toContinuousLinearMap
  change (𝓕 (E.compLpL 2 volume f) : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) =ᵐ[volume] _
  rw [rayleigh_horizontal_fourier_natural]
  exact E.coeFn_compLpL (𝓕 f)

open scoped BigOperators

private theorem weak_time_test {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (a b : ℝ) (hab : a ≤ b) (χ χ' : ℝ → ℂ)
    (hχ : ∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) (hχ' : ContinuousOn χ' (Set.Icc a b))
    (hχa : χ a = 0) (hχb : χ b = 0)
    (f : ℝ → Ω → Fin 5 → ℂ) (u : ℝ → Fin 5 → Lp ℂ 2 ν)
    (hU : ∀ j, ContinuousOn (fun t => u t j) (Set.Icc a b))
    (hRep : ∀ t ∈ Set.Icc a b, ∀ j, (fun η => f t η j) =ᵐ[ν] u t j)
    (hf : ∀ᵐ η ∂ν, ∀ j, ContinuousOn (fun t => f t η j) (Set.Icc a b))
    (i : Fin 5) (g : Ω → ℂ) (w : Fin 5 → Ω → ℂ)
    (hg : MemLp g 2 ν) (hw : ∀ j, MemLp (w j) 2 ν)
    (hE : ∀ᵐ η ∂ν, ∀ t ∈ Set.Icc a b, HasDerivAt (fun τ => f τ η i * g η)
      (∑ j : Fin 5, f t η j * w j η) t) :
    ∫ t in a..b, ∫ η,
      (χ' t * f t η i) * g η + ∑ j : Fin 5, (χ t * f t η j) * w j η ∂ν = 0 := by
  have hχc : ContinuousOn χ (Set.Icc a b) := fun t ht => (hχ t ht).continuousAt.continuousWithinAt
  let μ := volume.restrict (Set.Ioc a b)
  let R (p : ℝ × Ω) := (χ' p.1 * f p.1 p.2 i) * g p.2 +
    ∑ j : Fin 5, (χ p.1 * f p.1 p.2 j) * w j p.2
  have hI₁ := weak_integrable_product ν a b hab (fun t η => f t η i) (fun t => u t i)
    (fun t ht => hRep t ht i) (hf.mono fun η hη => hη i) (hU i) χ' hχ' g hg
  have hI₂ (j : Fin 5) := weak_integrable_product ν a b hab (fun t η => f t η j) (fun t => u t j)
    (fun t ht => hRep t ht j) (hf.mono fun η hη => hη j) (hU j) χ hχc (w j) (hw j)
  have hI : Integrable R (μ.prod ν) := hI₁.add (integrable_finsetSum _ (fun j _ => hI₂ j))
  change (∫ t in a..b, ∫ η, R (t,η) ∂ν) = 0
  rw [intervalIntegral_integral_swap (μ := ν) (f := fun t η => R (t,η))
    (by rw [Set.uIoc_of_le hab]; exact hI)]
  rw [← integral_zero (α := Ω) (G := ℂ) (μ := ν)]
  apply integral_congr_ae
  filter_upwards [hI.prod_left_ae, hE] with η hInt hODE
  have hDiff (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun τ => χ τ * (f τ η i * g η)) (R (t,η)) t := by
    have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    refine ((hχ t ht').mul (hODE t ht')).congr_deriv ?_
    dsimp only [R]
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  have hInt' : IntervalIntegrable (fun t => R (t,η)) volume a b := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff hInt', hχa, hχb, zero_mul, zero_mul, sub_self]

private theorem weak_fourierInv_derivative (i : Fin 2) (φ : RayleighHorizontalTest)
    (η : RayleighHorizontalFrequency) :
    (𝓕⁻ (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} φ)) η =
      -(Complex.I * ((((2 * Real.pi : ℝ) • η) i : ℝ) : ℂ)) * (𝓕⁻ φ) η := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hGrowth : (fun x : RayleighHorizontalFrequency => inner ℝ x (e i)).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  change (-(2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (inner ℝ · (e i)) (𝓕⁻ φ)) η = _
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hGrowth, Complex.real_smul, smul_eq_mul]
  change _ = -(Complex.I * ((((2 * Real.pi : ℝ) • η) i : ℝ) : ℂ)) * (𝓕⁻ φ) η
  rw [show inner ℝ η (e i) = η i from EuclideanSpace.inner_basisFun_real (Fin 2) η i, PiLp.smul_apply]
  simp only [smul_eq_mul]
  push_cast
  ring

private theorem weak_fourierInv_laplacian (φ : RayleighHorizontalTest) (η : RayleighHorizontalFrequency) :
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    (𝓕⁻ (Δ φ)) η = -((ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) : ℂ) * (𝓕⁻ φ) η := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [SchwartzMap.laplacian_eq_sum e, FourierTransform.fourierInv_sum]
  simp only [Fin.sum_univ_two]
  change (𝓕⁻ (∂_{e 0} (∂_{e 0} φ))) η + (𝓕⁻ (∂_{e 1} (∂_{e 1} φ))) η = _
  simp only [e, weak_fourierInv_derivative]
  push_cast
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

private theorem weak_fourierInv_adjoint (Pr Ra β : ℝ) (i : Fin 4)
    (φ : RayleighHorizontalTest) (η : RayleighHorizontalFrequency) (A : Fin 5 → ℂ) :
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    let d := ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
    let B : Fin 4 → ℂ :=
      ![-(Complex.I * (ξ 0 : ℂ)) * A 4 - ((Pr * d : ℝ) : ℂ) * A 0,
        -(Complex.I * (ξ 1 : ℂ)) * A 4 - ((Pr * d : ℝ) : ℂ) * A 1,
        -(Complex.I * (β : ℂ)) * A 4 - ((Pr * d : ℝ) : ℂ) * A 2 + ((Pr * Ra : ℝ) : ℂ) * A 3,
        A 2 - (d : ℂ) * A 3]
    ∑ j : Fin 5, A j * (𝓕⁻ (rayleighLayerAdjointTests Pr Ra β i φ j)) η = B i * (𝓕⁻ φ) η := by
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
  let D := Δ φ - (β ^ 2 : ℂ) • φ
  let ψ := (𝓕⁻ φ) η
  let J (s : RayleighHorizontalTest) : ℂ := (𝓕⁻ s : RayleighHorizontalTest) η
  let Z : RayleighHorizontalTest := 0
  have hZero : J Z = 0 := by simp [J,Z]
  have hφ : J φ = ψ := rfl
  have hΔ : J (Δ φ) = -((ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) : ℂ) * ψ := weak_fourierInv_laplacian φ η
  have hHom (r : ℂ) (s : RayleighHorizontalTest) : J (r • s) = r * J s := by
    unfold J
    rw [fourierInv_smul, smul_apply, smul_eq_mul]
  have hSub (s r : RayleighHorizontalTest) : J (s - r) = J s - J r := by
    unfold J
    rw [fourierInv_sub, SchwartzMap.sub_apply]
  have hD : J D = -(d : ℂ) * ψ := by
    change J (Δ φ - (β ^ 2 : ℂ) • φ) = _
    rw [hSub, hΔ, hHom, hφ]
    dsimp only [d]
    push_cast
    ring
  have hPr : J ((Pr : ℂ) • D) = -((Pr * d : ℝ) : ℂ) * ψ := by
    rw [hHom, hD]
    push_cast
    ring
  have hX : J (∂_{e 0} φ) = -(Complex.I * (ξ 0 : ℂ)) * ψ := weak_fourierInv_derivative 0 φ η
  have hY : J (∂_{e 1} φ) = -(Complex.I * (ξ 1 : ℂ)) * ψ := weak_fourierInv_derivative 1 φ η
  dsimp only
  rw [Fin.sum_univ_five]
  fin_cases i
  · change A 0 * J ((Pr : ℂ) • D) + A 1 * J Z + A 2 * J Z + A 3 * J Z + A 4 * J (∂_{e 0} φ) =
      (-(Complex.I * (ξ 0 : ℂ)) * A 4 - ((Pr * d : ℝ) : ℂ) * A 0) * ψ
    rw [hPr, hZero, hX]
    ring
  · change A 0 * J Z + A 1 * J ((Pr : ℂ) • D) + A 2 * J Z + A 3 * J Z + A 4 * J (∂_{e 1} φ) =
      (-(Complex.I * (ξ 1 : ℂ)) * A 4 - ((Pr * d : ℝ) : ℂ) * A 1) * ψ
    rw [hPr, hZero, hY]
    ring
  · change A 0 * J Z + A 1 * J Z + A 2 * J ((Pr : ℂ) • D) + A 3 * J ((Pr * Ra : ℂ) • φ) +
      A 4 * J (-(Complex.I * (β : ℂ)) • φ) =
      (-(Complex.I * (β : ℂ)) * A 4 - ((Pr * d : ℝ) : ℂ) * A 2 + ((Pr * Ra : ℝ) : ℂ) * A 3) * ψ
    rw [hPr, hZero, hHom, hHom, hφ]
    push_cast
    ring
  · change A 0 * J Z + A 1 * J Z + A 2 * J φ + A 3 * J D + A 4 * J Z = (A 2 - (d : ℂ) * A 3) * ψ
    rw [hZero, hφ, hD]
    ring

omit [Fact (0 < (2 : ℝ))] in
private theorem weak_fourier_Lp_pairing
    (h : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) (φ : RayleighHorizontalTest) :
    (∫ η, (𝓕⁻ φ) η * (𝓕 h : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) η) =
      ∫ x, φ x * h x := by
  let μ : Measure RayleighHorizontalFrequency := volume
  let H : Lp ℂ 2 μ := 𝓕 h
  let test : RayleighHorizontalTest := 𝓕⁻ φ
  let S := 𝓢'(RayleighHorizontalFrequency, ℂ)
  calc
    _ = (H : S) test := (Lp.toTemperedDistribution_apply H test).symm
    _ = (𝓕 (h : S) : S) test :=
      congrArg (fun T : S => T test) (Lp.fourier_toTemperedDistribution_eq h).symm
    _ = (h : S) φ := by
      rw [TemperedDistribution.fourier_apply]
      exact congrArg (fun test' => (h : S) test') (fourier_fourierInv_eq φ)
    _ = _ := Lp.toTemperedDistribution_apply h φ

private theorem weak_pairing_fourier (j : ℤ) (u : RayleighContinuousLayer)
    (φ : RayleighHorizontalTest) (F : RayleighHorizontalFrequency → ℂ)
    (hF : (fun η => rayleighLayerCoefficient u η j) =ᵐ[volume] F) :
    (∫ η, F η * (𝓕⁻ φ) η) = rayleighLayerPairing j u φ := by
  let h := rayleighLayerSlice j u
  let H : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency) := 𝓕 h
  let test : RayleighHorizontalTest := 𝓕⁻ φ
  have hEq : (⇑H) =ᵐ[volume] F := (rayleigh_layer_slice_fourier j u).trans hF
  calc
    _ = ∫ η, test η * H η := by
      apply integral_congr_ae
      filter_upwards [hEq] with η hη
      exact (mul_comm (F η) (test η)).trans (congrArg (test η * ·) hη.symm)
    _ = ∫ x, φ x * h x := weak_fourier_Lp_pairing h φ
    _ = _ := integral_congr_ae (.of_forall fun η => mul_comm (φ η) (h η))


set_option maxHeartbeats 1250000 in
/-- The actual Cartesian layer fields satisfy the spacetime weak momentum and
heat equations against an arbitrary horizontal Schwartz test, a signed
vertical Fourier test, and a local C¹ time test vanishing at the endpoints.
Finite sums of such separable tests follow by linearity. -/
theorem rayleigh_continuous_layer_weak_evolution (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (j : ℤ) (i : Fin 4) (φ : RayleighHorizontalTest)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (χ χ' : ℝ → ℂ)
    (hχ : ∀ t ∈ Set.Icc a b, HasDerivAt χ (χ' t) t) (hχ' : ContinuousOn χ' (Set.Icc a b))
    (hχa : χ a = 0) (hχb : χ b = 0) :
    let β := (j : ℝ) * Real.pi
    ∫ t in a..b, χ' t * rayleighLayerPairing j (v t.toNNReal i.castSucc) φ +
      χ t * ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k) (rayleighLayerAdjointTests Pr Ra β i φ k) = 0 := by
  obtain ⟨hv, hRep, hODE⟩ := hF
  let β := (j : ℝ) * Real.pi
  let f (t : ℝ) (η : RayleighHorizontalFrequency) := F η j t
  let u (t : ℝ) (k : Fin 5) := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    (rayleighLayerSlice j (v t.toNNReal k))
  let g := 𝓕⁻ φ
  let W (k : Fin 5) := 𝓕⁻ (rayleighLayerAdjointTests Pr Ra β i φ k)
  have hU (k : Fin 5) : ContinuousOn (fun t => u t k) (Set.Icc a b) :=
    ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ).continuous.comp
      ((rayleighLayerSlice j).continuous.comp ((continuous_apply k).comp
        (hv.comp continuous_real_toNNReal)))).continuousOn
  have hRep' (t : ℝ) (ht : t ∈ Set.Icc a b) (k : Fin 5) :
      (fun η => f t η k) =ᵐ[volume] u t k := by
    have ht' : (0 : ℝ) ≤ t := ha.le.trans ht.1
    filter_upwards [hRep t.toNNReal, rayleigh_layer_slice_fourier j (v t.toNNReal k)] with η hvη hFt
    have he := hvη j k
    rw [Real.coe_toNNReal _ ht'] at he
    exact he.symm.trans hFt.symm
  have hAxis : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), η ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hCont : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ k : Fin 5,
      ContinuousOn (fun t => f t η k) (Set.Icc a b) := by
    filter_upwards [hODE, hAxis] with η hη hn
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    let q := ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
    have hξ : ξ ≠ 0 := smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn
    have hq : 0 < q := by
      have he : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change 0 < ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
      rw [← he]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hξ)) (sq_nonneg _)
    have hs (k : Fin 4) : ContinuousOn (fun t => f t η k.castSucc) (Set.Icc a b) :=
      ((hη j).1 k).mono (fun _ ht => ha.le.trans ht.1)
    intro k
    fin_cases k
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · let K := ((-(Pr * Ra * β / q : ℝ) : ℂ) * Complex.I)
      apply ((hs 3).const_mul K).congr
      intro t ht
      have hP : -(q : ℂ) * f t η 4 = Complex.I * ((Pr * Ra * β : ℝ) : ℂ) * f t η 3 :=
        ((hη j).2 t (ha.trans_le ht.1)).2.2.2.2.2
      have hQ : -(q : ℂ) * (K * f t η 3) = Complex.I * ((Pr * Ra * β : ℝ) : ℂ) * f t η 3 := by
        dsimp only [K]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hq.ne'] <;> ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hq.ne')) (hP.trans hQ.symm)
  have hTestDeriv : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun τ => f τ η i.castSucc * g η)
        (∑ k : Fin 5, f t η k * W k η) t := by
    filter_upwards [hODE] with η hη
    intro t ht
    rw [show (∑ k : Fin 5, f t η k * W k η) = _ from weak_fourierInv_adjoint Pr Ra β i φ η (f t η)]
    have h := ((hη j).2 t (ha.trans_le ht.1)).2
    fin_cases i
    · exact h.1.mul_const _
    · exact h.2.1.mul_const _
    · exact h.2.2.1.mul_const _
    · exact h.2.2.2.1.mul_const _
  have hMem (ψ : RayleighHorizontalTest) : MemLp (ψ : RayleighHorizontalFrequency → ℂ) 2 volume :=
    ψ.memLp 2 (by norm_num) volume
  have hTime := weak_time_test volume a b hab χ χ' hχ hχ' hχa hχb
    f u hU hRep' hCont i.castSucc g (fun k η => W k η) (hMem g) (fun k => hMem (W k)) hTestDeriv
  dsimp only
  rw [intervalIntegral.integral_of_le hab] at hTime ⊢
  refine Eq.trans ?_ hTime
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc a b) measurableSet_Ioc] with t ht
  have ht' : 0 ≤ t := ha.le.trans ht.1.le
  have hPair (k : Fin 5) (ψ : RayleighHorizontalTest) :
      (∫ η, f t η k * (𝓕⁻ ψ) η) = rayleighLayerPairing j (v t.toNNReal k) ψ := by
    refine weak_pairing_fourier j (v t.toNNReal k) ψ _ ?_
    filter_upwards [hRep t.toNNReal] with η hη
    simpa only [Real.coe_toNNReal _ ht'] using hη j k
  have hInt (k : Fin 5) (ψ : RayleighHorizontalTest) :
      Integrable (fun η => f t η k * (𝓕⁻ ψ) η) volume :=
    ((memLp_congr_ae (hRep' t (Set.Ioc_subset_Icc_self ht) k)).2 (Lp.memLp (u t k))).integrable_mul (hMem (𝓕⁻ ψ))
  let R (k : Fin 5) (η : RayleighHorizontalFrequency) := (χ t * f t η k) * W k η
  let Z (η : RayleighHorizontalFrequency) := (χ' t * f t η i.castSucc) * g η
  have hR (k : Fin 5) : Integrable (R k) volume := by
    simpa only [R, mul_assoc, W] using (hInt k (rayleighLayerAdjointTests Pr Ra β i φ k)).const_mul (χ t)
  have hZ : Integrable Z volume := by
    simpa only [Z, mul_assoc, g] using (hInt i.castSucc φ).const_mul (χ' t)
  have hRval (k : Fin 5) : (∫ η, R k η) = χ t * rayleighLayerPairing j (v t.toNNReal k)
      (rayleighLayerAdjointTests Pr Ra β i φ k) := by
    simp_rw [R, mul_assoc, integral_const_mul, W, hPair]
  have hZval : (∫ η, Z η) = χ' t * rayleighLayerPairing j (v t.toNNReal i.castSucc) φ := by
    simp_rw [Z, mul_assoc, integral_const_mul, g, hPair]
  change _ = ∫ η, Z η + ∑ k, R k η
  rw [integral_add hZ (integrable_finsetSum _ (fun k _ => hR k)),
    integral_finsetSum _ (fun k _ => hR k), hZval, Finset.mul_sum]
  simp only [hRval, β]


private theorem weak_moving_memLp {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SFinite ν] (a b : ℝ) (hab : a ≤ b) (f : ℝ → Ω → ℂ) (u : ℝ → Lp ℂ 2 ν)
    (hRep : ∀ t ∈ Set.Icc a b, f t =ᵐ[ν] u t)
    (hCont : ∀ᵐ η ∂ν, ContinuousOn (fun t => f t η) (Set.Icc a b))
    (hU : ContinuousOn u (Set.Icc a b)) :
    MemLp (Function.uncurry f) 2 ((volume.restrict (Set.Ioc a b)).prod ν) := by
  let μ := volume.restrict (Set.Ioc a b)
  let c (t : ℝ) := max a (min t b)
  have hc (t : ℝ) : c t ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hC : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  obtain ⟨C,hBound⟩ := isCompact_Icc.bddAbove_image hU.norm
  have hF : ∀ᵐ η ∂ν, Continuous (fun t => f (c t) η) :=
    hCont.mono (fun _ hη => hη.comp_continuous hC hc)
  refine MemLp.ae_eq ?_ (weak_memLp_product μ ν (f ∘ c) (u ∘ c)
    (fun t => hRep (c t) (hc t)) hF C (fun t => hBound (Set.mem_image_of_mem _ (hc t))))
  have hT : ∀ᵐ t ∂μ, t ∈ Set.Ioc a b := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hT] with p hp
  have hta : a ≤ p.1 := hp.1.le
  have htb : p.1 ≤ b := hp.2
  change f (c p.1) p.2 = f p.1 p.2
  simp [c, min_eq_left htb, max_eq_right hta]

private theorem weak_moving_adjoint_continuous (Pr Ra β : ℝ) (i : Fin 4) (k : Fin 5) :
    Continuous (fun ψ => rayleighLayerAdjointTests Pr Ra β i ψ k) := by
  have hD : Continuous (fun ψ : RayleighHorizontalTest => Δ ψ - (β ^ 2 : ℂ) • ψ) :=
    (LineDeriv.laplacianCLM ℝ RayleighHorizontalFrequency RayleighHorizontalTest).continuous.sub
      (continuous_const_smul (β ^ 2 : ℂ))
  fin_cases i <;> fin_cases k <;> simp [rayleighLayerAdjointTests] <;>
    first
    | exact continuous_const
    | exact continuous_id
    | exact (continuous_const_smul _).comp hD
    | exact hD
    | exact continuous_const_smul _
    | exact LineDeriv.continuous_lineDerivOp _


private theorem weak_moving_testLp (a b : ℝ) (hab : a ≤ b)
    (ψ : ℝ → RayleighHorizontalTest) (hψ : ContinuousOn ψ (Set.Icc a b)) :
    MemLp (fun p : ℝ × RayleighHorizontalFrequency => (𝓕⁻ (ψ p.1)) p.2) 2
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
  have hΦ : ContinuousOn (fun t => 𝓕⁻ (ψ t)) (Set.Icc a b) :=
    continuous_fourierInv.comp_continuousOn hψ
  refine weak_moving_memLp _ a b hab (fun t η => (𝓕⁻ (ψ t)) η)
    (fun t => (𝓕⁻ (ψ t)).toLp 2) (fun t _ => ((𝓕⁻ (ψ t)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume).symm)
    (.of_forall fun η => ?_) (SchwartzMap.continuous_toLp.comp_continuousOn hΦ)
  exact ((BoundedContinuousFunction.evalCLM ℂ η).continuous.comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ RayleighHorizontalFrequency ℂ).continuous).comp_continuousOn hΦ

private noncomputable def weak_moving_eval (η : RayleighHorizontalFrequency) :
    Lp ℂ 1 (volume : Measure RayleighHorizontalFrequency) →L[ℝ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ η).comp
    (Real.Lp.fourierTransformInvCLM RayleighHorizontalFrequency ℂ)).restrictScalars ℝ

private theorem weak_moving_eval_eq (ψ : RayleighHorizontalTest)
    (η : RayleighHorizontalFrequency) :
    weak_moving_eval η (ψ.toLp 1) = (𝓕⁻ ψ) η := by
  simp only [weak_moving_eval, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
  exact (Real.fourierInv_congr_ae
    (ψ.coeFn_toLp (by norm_num : (1 : ℝ≥0∞) ≠ 0) volume) η).trans
      (congrFun (SchwartzMap.fourierInv_coe ψ) η).symm

omit [Fact (0 < (2 : ℝ))] in
private theorem weak_moving_map_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (u : ℝ → E) (u' : E) (t : ℝ) (h : HasDerivAt u u' t)
    (g : ℝ → ℂ) (g' : ℂ) (hFun : ∀ s, L (u s) = g s) (hVal : L u' = g') :
    HasDerivAt g g' t := by
  rw [← funext hFun, ← hVal]
  exact L.hasFDerivAt.comp_hasDerivAt t h

set_option maxHeartbeats 500000 in
private theorem weak_moving_fourier_deriv (φ φ' : ℝ → RayleighHorizontalTest)
    (η : RayleighHorizontalFrequency) (t : ℝ)
    (h : HasDerivAt (fun s => (φ s).toLp 1) ((φ' t).toLp 1) t) :
    HasDerivAt (fun s => (𝓕⁻ (φ s)) η) ((𝓕⁻ (φ' t)) η) t := by
  refine @weak_moving_map_deriv (Lp ℂ 1 (volume : Measure RayleighHorizontalFrequency)) _ _
    (weak_moving_eval η) (fun s => (φ s).toLp 1) ((φ' t).toLp 1) t h
    (fun s => (𝓕⁻ (φ s)) η) ((𝓕⁻ (φ' t)) η) ?_ ?_
  · intro s
    exact weak_moving_eval_eq (φ s) η
  · exact weak_moving_eval_eq (φ' t) η

set_option maxHeartbeats 3500000 in
/-- The weak momentum and heat equations with a time-dependent horizontal
Schwartz test in any signed vertical Fourier mode. The time derivative is
taken in horizontal L¹ and is itself a continuous Schwartz family on the
test interval. -/
theorem rayleigh_continuous_layer_weak_moving_test (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (j : ℤ) (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (φ φ' : ℝ → RayleighHorizontalTest)
    (hφ : ContinuousOn φ (Set.Icc a b)) (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (φ s).toLp 1) ((φ' t).toLp 1) t)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    let β := (j : ℝ) * Real.pi
    ∫ t in a..b, rayleighLayerPairing j (v t.toNNReal i.castSucc) (φ' t) +
      ∑ k : Fin 5, rayleighLayerPairing j (v t.toNNReal k)
        (rayleighLayerAdjointTests Pr Ra β i (φ t) k) = 0 := by
  obtain ⟨hv, hRep, hODE⟩ := hF
  let β := (j : ℝ) * Real.pi
  let f (t : ℝ) (η : RayleighHorizontalFrequency) := F η j t
  let u (t : ℝ) (k : Fin 5) := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    (rayleighLayerSlice j (v t.toNNReal k))
  have hU (k : Fin 5) : ContinuousOn (fun t => u t k) (Set.Icc a b) :=
    ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ).continuous.comp
      ((rayleighLayerSlice j).continuous.comp ((continuous_apply k).comp
        (hv.comp continuous_real_toNNReal)))).continuousOn
  have hRep' (t : ℝ) (ht : t ∈ Set.Icc a b) (k : Fin 5) :
      (fun η => f t η k) =ᵐ[volume] u t k := by
    have ht' : (0 : ℝ) ≤ t := ha.le.trans ht.1
    filter_upwards [hRep t.toNNReal, rayleigh_layer_slice_fourier j (v t.toNNReal k)] with η hvη hFt
    have he := hvη j k
    rw [Real.coe_toNNReal _ ht'] at he
    exact he.symm.trans hFt.symm
  have hAxis : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), η ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hCont : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ k : Fin 5,
      ContinuousOn (fun t => f t η k) (Set.Icc a b) := by
    filter_upwards [hODE, hAxis] with η hη hn
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    let q := ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
    have hξ : ξ ≠ 0 := smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn
    have hq : 0 < q := by
      have he : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change 0 < ξ 0 ^ 2 + ξ 1 ^ 2 + β ^ 2
      rw [← he]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hξ)) (sq_nonneg _)
    have hs (k : Fin 4) : ContinuousOn (fun t => f t η k.castSucc) (Set.Icc a b) :=
      ((hη j).1 k).mono (fun _ ht => ha.le.trans ht.1)
    intro k
    fin_cases k
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · let K := ((-(Pr * Ra * β / q : ℝ) : ℂ) * Complex.I)
      apply ((hs 3).const_mul K).congr
      intro t ht
      have hP : -(q : ℂ) * f t η 4 = Complex.I * ((Pr * Ra * β : ℝ) : ℂ) * f t η 3 :=
        ((hη j).2 t (ha.trans_le ht.1)).2.2.2.2.2
      have hQ : -(q : ℂ) * (K * f t η 3) = Complex.I * ((Pr * Ra * β : ℝ) : ℂ) * f t η 3 := by
        dsimp only [K]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hq.ne'] <;> ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hq.ne')) (hP.trans hQ.symm)
  let μ := volume.restrict (Set.Ioc a b)
  let g (t : ℝ) := 𝓕⁻ (φ t)
  let G (t : ℝ) := 𝓕⁻ (φ' t)
  let A (t : ℝ) (k : Fin 5) := rayleighLayerAdjointTests Pr Ra β i (φ t) k
  let W (t : ℝ) (k : Fin 5) := 𝓕⁻ (A t k)
  let R (t : ℝ) (η : RayleighHorizontalFrequency) :=
    f t η i.castSucc * G t η + ∑ k : Fin 5, f t η k * W t k η
  have hAd (k : Fin 5) : ContinuousOn (fun t => A t k) (Set.Icc a b) :=
    (weak_moving_adjoint_continuous Pr Ra β i k).comp_continuousOn hφ
  have hLp (k : Fin 5) :
      MemLp (fun p : ℝ × RayleighHorizontalFrequency => f p.1 p.2 k) 2 (μ.prod volume) :=
    weak_moving_memLp volume a b hab (fun t η => f t η k)
      (fun t => u t k) (fun t ht => hRep' t ht k) (hCont.mono fun _ hη => hη k) (hU k)
  have hIG : Integrable (fun p => f p.1 p.2 i.castSucc * G p.1 p.2) (μ.prod volume) :=
    (hLp i.castSucc).integrable_mul (weak_moving_testLp a b hab φ' hφ')
  have hIW (k : Fin 5) : Integrable (fun p => f p.1 p.2 k * W p.1 k p.2) (μ.prod volume) :=
    (hLp k).integrable_mul (weak_moving_testLp a b hab (fun t => A t k) (hAd k))
  have hI : Integrable (Function.uncurry R) (μ.prod volume) :=
    hIG.add (integrable_finsetSum _ fun k _ => hIW k)
  have hZero : (∫ t in a..b, ∫ η, R t η) = 0 := by
    rw [intervalIntegral_integral_swap (μ := volume) (f := R)
      (by rw [Set.uIoc_of_le hab]; exact hI)]
    rw [← integral_zero (α := RayleighHorizontalFrequency) (G := ℂ) (μ := volume)]
    apply integral_congr_ae
    filter_upwards [hI.prod_left_ae, hODE] with η hη hMode
    have hDiff (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (fun τ => f τ η i.castSucc * g τ η) (R t η) t := by
      have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
      have hT := weak_moving_fourier_deriv φ φ' η t (hDeriv t ht')
      have hP := ((hMode j).2 t (ha.trans_le ht'.1)).2
      have hAdj := weak_fourierInv_adjoint Pr Ra β i (φ t) η (f t η)
      dsimp only [R, G, W, A]
      rw [hAdj, add_comm]
      fin_cases i
      · exact hP.1.mul hT
      · exact hP.2.1.mul hT
      · exact hP.2.2.1.mul hT
      · exact hP.2.2.2.1.mul hT
    have hInt : IntervalIntegrable (fun t => R t η) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hη
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff hInt]
    simp [g, hφa, hφb]
  dsimp only
  rw [intervalIntegral.integral_of_le hab] at hZero ⊢
  refine Eq.trans ?_ hZero
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc a b) measurableSet_Ioc] with t ht
  have ht' : 0 ≤ t := ha.le.trans ht.1.le
  have hPair (k : Fin 5) (ψ : RayleighHorizontalTest) :
      (∫ η, f t η k * (𝓕⁻ ψ) η) = rayleighLayerPairing j (v t.toNNReal k) ψ := by
    refine weak_pairing_fourier j (v t.toNNReal k) ψ _ ?_
    filter_upwards [hRep t.toNNReal] with η hη
    simpa only [Real.coe_toNNReal _ ht'] using hη j k
  have hInt (k : Fin 5) (ψ : RayleighHorizontalTest) :
      Integrable (fun η => f t η k * (𝓕⁻ ψ) η) volume :=
    ((memLp_congr_ae (hRep' t (Set.Ioc_subset_Icc_self ht) k)).2
      (Lp.memLp (u t k))).integrable_mul ((𝓕⁻ ψ).memLp 2 (by norm_num) volume)
  let X (η : RayleighHorizontalFrequency) := f t η i.castSucc * (𝓕⁻ (φ' t)) η
  let Y (k : Fin 5) (η : RayleighHorizontalFrequency) := f t η k * (𝓕⁻ (A t k)) η
  have hX : Integrable X volume := hInt i.castSucc (φ' t)
  have hY (k : Fin 5) : Integrable (Y k) volume := hInt k (A t k)
  calc
    _ = (∫ η, X η) + ∑ k, ∫ η, Y k η :=
      congrArg₂ (· + ·) (hPair i.castSucc (φ' t)).symm
        (Finset.sum_congr rfl fun k _ => (hPair k (A t k)).symm)
    _ = ∫ η, X η + ∑ k, Y k η := by
      rw [integral_add hX (integrable_finsetSum _ fun k _ => hY k),
        integral_finsetSum _ (fun k _ => hY k)]
    _ = ∫ η, R t η := rfl


set_option maxHeartbeats 800000 in
/-- Incompressibility and the pressure Poisson equation of the actual layer
trajectory, tested in physical horizontal space at each signed vertical
mode. -/
theorem rayleigh_continuous_layer_weak_constraints (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (j : ℤ) (φ : RayleighHorizontalTest) (t : ℝ≥0) (ht : 0 < t) :
    let β := (j : ℝ) * Real.pi
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    rayleighLayerPairing j (v t 0) (- ∂_{e 0} φ) +
      rayleighLayerPairing j (v t 1) (- ∂_{e 1} φ) +
        (Complex.I * (β : ℂ)) * rayleighLayerPairing j (v t 2) φ = 0 ∧
    rayleighLayerPairing j (v t 4) (Δ φ - (β ^ 2 : ℂ) • φ) =
      (Complex.I * ((Pr * Ra * β : ℝ) : ℂ)) * rayleighLayerPairing j (v t 3) φ := by
  obtain ⟨_, hRep, hODE⟩ := hF
  let β := (j : ℝ) * Real.pi
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let A (k : Fin 5) (ψ : RayleighHorizontalTest) (η : RayleighHorizontalFrequency) :=
    F η j (t : ℝ) k * (𝓕⁻ ψ) η
  have hPair (k : Fin 5) (ψ : RayleighHorizontalTest) :
      (∫ η, A k ψ η) = rayleighLayerPairing j (v t k) ψ :=
    weak_pairing_fourier j (v t k) ψ _ ((hRep t).mono (fun η hη => hη j k))
  have hInt (k : Fin 5) (ψ : RayleighHorizontalTest) : Integrable (A k ψ) volume := by
    have hEq := (rayleigh_layer_slice_fourier j (v t k)).trans ((hRep t).mono (fun η hη => hη j k))
    have hBase : MemLp ((𝓕 (rayleighLayerSlice j (v t k)) : Lp ℂ 2
        (volume : Measure RayleighHorizontalFrequency)) : RayleighHorizontalFrequency → ℂ) 2 volume :=
      Lp.memLp _
    exact ((memLp_congr_ae hEq).1 hBase).integrable_mul
      ((𝓕⁻ ψ : RayleighHorizontalTest).memLp 2 (by norm_num) volume)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  dsimp only
  constructor
  · let m := Complex.I * (β : ℂ)
    have h0 := hInt 0 (- ∂_{e 0} φ)
    have h1 := hInt 1 (- ∂_{e 1} φ)
    have h2 := (hInt 2 φ).const_mul m
    have hSum : (∫ η, A 0 (- ∂_{e 0} φ) η + A 1 (- ∂_{e 1} φ) η + m * A 2 φ η) =
        rayleighLayerPairing j (v t 0) (- ∂_{e 0} φ) + rayleighLayerPairing j (v t 1) (- ∂_{e 1} φ) +
          m * rayleighLayerPairing j (v t 2) φ := by
      have h01 : Integrable (fun η => A 0 (- ∂_{e 0} φ) η + A 1 (- ∂_{e 1} φ) η) volume := h0.add h1
      have hFirst := integral_add (f := fun η => A 0 (- ∂_{e 0} φ) η + A 1 (- ∂_{e 1} φ) η)
        (g := fun η => m * A 2 φ η) h01 h2
      have hLast := integral_add (f := A 0 (- ∂_{e 0} φ)) (g := A 1 (- ∂_{e 1} φ)) h0 h1
      calc
        _ = (∫ η, A 0 (- ∂_{e 0} φ) η + A 1 (- ∂_{e 1} φ) η) + ∫ η, m * A 2 φ η := hFirst
        _ = _ := by rw [hLast, integral_const_mul, hPair, hPair, hPair]
    change _ + _ + m * rayleighLayerPairing j (v t 2) φ = 0
    rw [← hSum]
    rw [← integral_zero (α := RayleighHorizontalFrequency) (G := ℂ) (μ := volume)]
    apply integral_congr_ae
    filter_upwards [hODE] with η hη
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    have hd := ((hη j).2 (t : ℝ) ht').1
    have hx := weak_fourierInv_derivative 0 φ η
    have hy := weak_fourierInv_derivative 1 φ η
    simp only [A, e, m, fourierInv_neg, SchwartzMap.neg_apply, hx, hy]
    linear_combination (Complex.I * (𝓕⁻ φ) η) * hd
  · rw [← hPair, ← hPair, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hODE] with η hη
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    have hp := ((hη j).2 (t : ℝ) ht').2.2.2.2.2
    have hΔ := weak_fourierInv_laplacian φ η
    simp only [A, fourierInv_sub, fourierInv_smul, SchwartzMap.smul_apply, SchwartzMap.sub_apply,
      smul_eq_mul, hΔ]
    push_cast at hp ⊢
    linear_combination ((𝓕⁻ φ) η) * hp

end Coelestis.ContinuumMechanics
