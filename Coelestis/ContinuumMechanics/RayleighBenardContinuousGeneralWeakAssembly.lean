import Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakDensityAssembly

/-!
# FL-20 · Nonseparable weak tests on the continuous reflected layer

Finite signed vertical Fourier tests extend to a test whose vertical
profile can vary with horizontal position and time. The test class
records its actual spacetime derivative fields in layer L² and
compatibility with time-dependent horizontal Schwartz slices.
The weak identity uses the physical nested L² integral.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators lp

namespace Coelestis.ContinuumMechanics

variable [Fact (0 < (2 : ℝ))]

local notation "X" => RayleighHorizontalFrequency
local notation "μH" => (volume : Measure X)
local notation "ν" => AddCircle.haarAddCircle (T := (2 : ℝ))
local notation "Vertical" => Lp ℂ 2 ν
local notation "Layer" => RayleighContinuousLayer

/-- A nonseparable layer test specified by its L² value, time derivative,
and five physical adjoint fields. The conjugate coefficients are moving
horizontal Schwartz tests. Their signed adjoints use the physical angular
frequency $j\pi$. -/
structure RayleighContinuousWeakTest (Pr Ra : ℝ) (i : Fin 4) (a b : ℝ) where
  value : ℝ → Layer
  timeDerivative : ℝ → Layer
  adjoint : ℝ → Fin 5 → Layer
  mode : ℤ → ℝ → RayleighHorizontalTest
  modeTimeDerivative : ℤ → ℝ → RayleighHorizontalTest
  continuousTimeDerivative : ContinuousOn timeDerivative (Icc a b)
  continuousAdjoint : ∀ k, ContinuousOn (fun t => adjoint t k) (Icc a b)
  continuousMode : ∀ j, ContinuousOn (mode j) (Icc a b)
  continuousModeTimeDerivative : ∀ j, ContinuousOn (modeTimeDerivative j) (Icc a b)
  hasModeTimeDerivative : ∀ j t, t ∈ Icc a b →
    HasDerivAt (fun s => (mode j s).toLp 1) ((modeTimeDerivative j t).toLp 1) t
  modeLeft : ∀ j, mode j a = 0
  modeRight : ∀ j, mode j b = 0
  valueMode : ∀ j t, t ∈ Icc a b →
    rayleighLayerSlice j (value t) =ᵐ[μH] fun x => starRingEnd ℂ (mode j t x)
  timeDerivativeMode : ∀ j t, t ∈ Icc a b →
    rayleighLayerSlice j (timeDerivative t) =ᵐ[μH] fun x => starRingEnd ℂ (modeTimeDerivative j t x)
  adjointMode : ∀ j t, t ∈ Icc a b → ∀ k,
    rayleighLayerSlice j (adjoint t k) =ᵐ[μH] fun x =>
      starRingEnd ℂ (rayleighLayerAdjointTests Pr Ra ((j : ℝ) * Real.pi) i (mode j t) k x)

open private verticalCutoff_eq_inner verticalCutoff_criterion from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakDensityAssembly

private noncomputable def generalVerticalCLM (N : ℕ) : Vertical →L[ℂ] Vertical :=
  ∑ j ∈ rayleighVerticalModes N,
    (innerSL ℂ ((AddCircle.fourierBasis (T := (2 : ℝ))) j)).smulRight
      ((AddCircle.fourierBasis (T := (2 : ℝ))) j)

private theorem generalVerticalCLM_apply (N : ℕ) (w : Vertical) :
    generalVerticalCLM N w = rayleighVerticalCutoff N w := by
  rw [verticalCutoff_eq_inner]
  simp only [generalVerticalCLM, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private noncomputable def generalLayerCutoff (N : ℕ) : Layer →L[ℂ] Layer :=
  (generalVerticalCLM N).compLpL 2 μH

private theorem generalLayerCutoff_bound (N : ℕ) (w : Layer) :
    ‖generalLayerCutoff N w‖ ≤ ‖w‖ := by
  have h : ‖generalVerticalCLM N‖ ≤ 1 := by
    refine (generalVerticalCLM N).opNorm_le_bound zero_le_one (fun u => ?_)
    simpa only [generalVerticalCLM_apply, one_mul] using (verticalCutoff_criterion N).2 u
  exact ((generalLayerCutoff N).le_opNorm w).trans
    ((mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le (generalVerticalCLM N)).trans h) (norm_nonneg _)).trans_eq
      (one_mul _))

private theorem generalLayerCutoff_ae (N : ℕ) (w : Layer) :
    generalLayerCutoff N w =ᵐ[μH] fun x => rayleighVerticalCutoff N (w x) := by
  simpa only [generalLayerCutoff, generalVerticalCLM_apply] using
    (generalVerticalCLM N).coeFn_compLpL (p := 2) (μ := μH) w

private theorem layerNormSq (w : Layer) : ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μH := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re]
  · simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
  · exact MeasureTheory.L2.integrable_inner w w

private theorem generalLayerCutoff_tendsto (w : Layer) :
    Tendsto (fun N => generalLayerCutoff N w) atTop (𝓝 w) := by
  have h := rayleigh_vertical_spacetime_cutoffs (⇑w) (Lp.memLp w)
  have hEq (N : ℕ) : ‖generalLayerCutoff N w - w‖ ^ 2 =
      ∫ x, ‖rayleighVerticalCutoff N (w x) - w x‖ ^ 2 ∂μH := by
    rw [layerNormSq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (generalLayerCutoff N w) w, generalLayerCutoff_ae N w] with x hx hC
    rw [hx]
    change ‖generalLayerCutoff N w x - w x‖ ^ 2 = _
    rw [hC]
  have hNorm : Tendsto (fun N => ‖generalLayerCutoff N w - w‖) atTop (𝓝 0) := by
    have hRoot := Real.continuous_sqrt.continuousAt (x := 0) |>.tendsto.comp h
    simpa only [Function.comp_def, ← hEq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hRoot
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm

private theorem generalLayerSlice_ae (j : ℤ) (w : Layer) :
    rayleighLayerSlice j w =ᵐ[μH] fun x =>
      ⟪(AddCircle.fourierBasis (T := (2 : ℝ))) j, w x⟫_ℂ := by
  let B := AddCircle.fourierBasis (T := (2 : ℝ))
  let J : Vertical →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp B.repr.toLinearIsometry.toContinuousLinearMap
  have hJ := J.coeFn_compLpL (p := 2) (μ := μH) w
  filter_upwards [hJ] with x hx
  change rayleighLayerSlice j w x = B.repr (w x) j at hx
  rw [hx, HilbertBasis.repr_apply_apply]

set_option maxHeartbeats 1000000 in
private theorem generalLayerPairing_cutoff (N : ℕ) (u w : Layer) :
    ⟪u, generalLayerCutoff N w⟫_ℂ =
      ∑ j ∈ rayleighVerticalModes N, ⟪rayleighLayerSlice j u, rayleighLayerSlice j w⟫_ℂ := by
  simp only [MeasureTheory.L2.inner_def]
  rw [← integral_finsetSum _ (fun j _ => MeasureTheory.L2.integrable_inner
    (rayleighLayerSlice j u) (rayleighLayerSlice j w))]
  apply integral_congr_ae
  filter_upwards [generalLayerCutoff_ae N w, ae_all_iff.2 (fun j => generalLayerSlice_ae j u),
    ae_all_iff.2 (fun j => generalLayerSlice_ae j w)] with x hC hU hW
  change ⟪u x, generalLayerCutoff N w x⟫_ℂ = ∑ j ∈ rayleighVerticalModes N,
    ⟪rayleighLayerSlice j u x, rayleighLayerSlice j w x⟫_ℂ
  rw [hC, verticalCutoff_eq_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hU, hW, inner_smul_right, RCLike.inner_apply', inner_conj_symm, mul_comm]

private theorem generalLayerPairing_mode (j : ℤ) (u w : Layer) (φ : RayleighHorizontalTest)
    (h : rayleighLayerSlice j w =ᵐ[μH] fun x => starRingEnd ℂ (φ x)) :
    ⟪rayleighLayerSlice j u, rayleighLayerSlice j w⟫_ℂ =
      starRingEnd ℂ (rayleighLayerPairing j u φ) := by
  rw [MeasureTheory.L2.inner_def, rayleighLayerPairing, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, RCLike.inner_apply', map_mul]

private theorem generalLayerPairing_continuousOn {a b : ℝ} (u w : ℝ → Layer)
    (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b)) (N : ℕ) :
    ContinuousOn (fun t => ⟪u t, generalLayerCutoff N (w t)⟫_ℂ) (Icc a b) :=
  hu.inner ((generalLayerCutoff N).continuous.comp_continuousOn hw)

private theorem generalLayerPairing_time_limit {a b : ℝ} (hab : a ≤ b) (u w : ℝ → Layer)
    (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b)) :
    Tendsto (fun N => ∫ t in a..b, ⟪u t, generalLayerCutoff N (w t)⟫_ℂ) atTop
      (𝓝 (∫ t in a..b, ⟪u t, w t⟫_ℂ)) := by
  have hSub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hu.norm.mul hw.norm)
  simp only [intervalIntegral.integral_of_le hab]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro N
    exact ((generalLayerPairing_continuousOn u w hu hw N).mono hSub).aestronglyMeasurable measurableSet_Ioc
  · exact integrable_const _
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (generalLayerCutoff_bound N (w t)) (norm_nonneg _)).trans
        (hC (mem_image_of_mem _ (hSub ht))))
  · exact ae_of_all _ (fun t =>
      ((innerSL ℂ (u t)).continuous.tendsto (w t)).comp (generalLayerCutoff_tendsto (w t)))

private theorem generalWeakMode_integral (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ψ : RayleighContinuousWeakTest Pr Ra i a b) (j : ℤ) :
    (∫ t in a..b, ⟪rayleighLayerSlice j (v t.toNNReal i.castSucc),
        rayleighLayerSlice j (ψ.timeDerivative t)⟫_ℂ +
      ∑ k : Fin 5, ⟪rayleighLayerSlice j (v t.toNNReal k),
        rayleighLayerSlice j (ψ.adjoint t k)⟫_ℂ) = 0 := by
  have hW := rayleigh_continuous_layer_weak_moving_test Pr Ra v F hF j i a b ha hab
    (ψ.mode j) (ψ.modeTimeDerivative j) (ψ.continuousMode j) (ψ.continuousModeTimeDerivative j)
    (ψ.hasModeTimeDerivative j) (ψ.modeLeft j) (ψ.modeRight j)
  have hStar := congrArg (starRingEnd ℂ) hW
  rw [map_zero, ← intervalIntegral.intervalIntegral_conj] at hStar
  refine (intervalIntegral.integral_congr (fun t ht => ?_)).trans hStar
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  rw [generalLayerPairing_mode j _ _ _ (ψ.timeDerivativeMode j t ht')]
  simp only [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact generalLayerPairing_mode j _ _ _ (ψ.adjointMode j t ht' k)

private theorem generalWeakCutoff_integral (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ψ : RayleighContinuousWeakTest Pr Ra i a b) (N : ℕ) :
    (∫ t in a..b, ⟪v t.toNNReal i.castSucc, generalLayerCutoff N (ψ.timeDerivative t)⟫_ℂ +
      ∑ k : Fin 5, ⟪v t.toNNReal k, generalLayerCutoff N (ψ.adjoint t k)⟫_ℂ) = 0 := by
  let U (t : ℝ) (k : Fin 5) := v t.toNNReal k
  let A (t : ℝ) (j : ℤ) :=
    ⟪rayleighLayerSlice j (U t i.castSucc), rayleighLayerSlice j (ψ.timeDerivative t)⟫_ℂ
  let B (t : ℝ) (j : ℤ) (k : Fin 5) :=
    ⟪rayleighLayerSlice j (U t k), rayleighLayerSlice j (ψ.adjoint t k)⟫_ℂ
  have hU (k : Fin 5) : ContinuousOn (fun t => U t k) (Icc a b) :=
    ((continuous_apply k).comp (hF.1.comp continuous_real_toNNReal)).continuousOn
  have hA (j : ℤ) : ContinuousOn (fun t => A t j) (Icc a b) :=
    ((rayleighLayerSlice j).continuous.comp_continuousOn (hU i.castSucc)).inner
      ((rayleighLayerSlice j).continuous.comp_continuousOn ψ.continuousTimeDerivative)
  have hB (j : ℤ) (k : Fin 5) : ContinuousOn (fun t => B t j k) (Icc a b) :=
    ((rayleighLayerSlice j).continuous.comp_continuousOn (hU k)).inner
      ((rayleighLayerSlice j).continuous.comp_continuousOn (ψ.continuousAdjoint k))
  have hI (j : ℤ) : IntervalIntegrable (fun t => A t j + ∑ k : Fin 5, B t j k) volume a b :=
    ((hA j).add (continuousOn_finsetSum _ (fun k _ => hB j k))).intervalIntegrable_of_Icc hab
  calc
    _ = ∫ t in a..b, ∑ j ∈ rayleighVerticalModes N, (A t j + ∑ k : Fin 5, B t j k) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [generalLayerPairing_cutoff]
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ rayleighVerticalModes N, ∫ t in a..b, A t j + ∑ k : Fin 5, B t j k :=
      intervalIntegral.integral_finsetSum (fun j _ => hI j)
    _ = 0 := Finset.sum_eq_zero (fun j _ => generalWeakMode_integral Pr Ra v F hF i a b ha hab ψ j)

/-- The Cartesian weak momentum and heat equations hold for every
layer test in the nonseparable class, in the actual physical L² inner
product integrated over the compact positive-time interval. -/
theorem rayleigh_continuous_layer_weak_nonseparable_test (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ψ : RayleighContinuousWeakTest Pr Ra i a b) :
    (∫ t in a..b, ⟪v t.toNNReal i.castSucc, ψ.timeDerivative t⟫_ℂ +
      ∑ k : Fin 5, ⟪v t.toNNReal k, ψ.adjoint t k⟫_ℂ) = 0 := by
  let U (t : ℝ) (k : Fin 5) := v t.toNNReal k
  let P (N : ℕ) (t : ℝ) := ⟪U t i.castSucc, generalLayerCutoff N (ψ.timeDerivative t)⟫_ℂ
  let Q (N : ℕ) (t : ℝ) (k : Fin 5) := ⟪U t k, generalLayerCutoff N (ψ.adjoint t k)⟫_ℂ
  let p (t : ℝ) := ⟪U t i.castSucc, ψ.timeDerivative t⟫_ℂ
  let q (t : ℝ) (k : Fin 5) := ⟪U t k, ψ.adjoint t k⟫_ℂ
  have hU (k : Fin 5) : ContinuousOn (fun t => U t k) (Icc a b) :=
    ((continuous_apply k).comp (hF.1.comp continuous_real_toNNReal)).continuousOn
  have hP : Tendsto (fun N => ∫ t in a..b, P N t) atTop (𝓝 (∫ t in a..b, p t)) :=
    generalLayerPairing_time_limit hab _ _ (hU i.castSucc) ψ.continuousTimeDerivative
  have hQ (k : Fin 5) : Tendsto (fun N => ∫ t in a..b, Q N t k) atTop (𝓝 (∫ t in a..b, q t k)) :=
    generalLayerPairing_time_limit hab _ _ (hU k) (ψ.continuousAdjoint k)
  have hIP (N : ℕ) : IntervalIntegrable (P N) volume a b :=
    (generalLayerPairing_continuousOn _ _ (hU i.castSucc) ψ.continuousTimeDerivative N).intervalIntegrable_of_Icc hab
  have hIQ (N : ℕ) (k : Fin 5) : IntervalIntegrable (fun t => Q N t k) volume a b :=
    (generalLayerPairing_continuousOn _ _ (hU k) (ψ.continuousAdjoint k) N).intervalIntegrable_of_Icc hab
  have hp : IntervalIntegrable p volume a b := ((hU i.castSucc).inner
    ψ.continuousTimeDerivative).intervalIntegrable_of_Icc hab
  have hq (k : Fin 5) : IntervalIntegrable (fun t => q t k) volume a b :=
    ((hU k).inner (ψ.continuousAdjoint k)).intervalIntegrable_of_Icc hab
  have hIQsum (N : ℕ) : IntervalIntegrable (fun t => ∑ k : Fin 5, Q N t k) volume a b :=
    (continuousOn_finsetSum _ (fun k _ =>
      generalLayerPairing_continuousOn _ _ (hU k) (ψ.continuousAdjoint k) N)).intervalIntegrable_of_Icc hab
  have hqsum : IntervalIntegrable (fun t => ∑ k : Fin 5, q t k) volume a b :=
    (continuousOn_finsetSum _ (fun k _ =>
      (hU k).inner (ψ.continuousAdjoint k))).intervalIntegrable_of_Icc hab
  have hNP (N : ℕ) :
      (∫ t in a..b, P N t) + (∑ k : Fin 5, ∫ t in a..b, Q N t k) = 0 := by
    rw [← intervalIntegral.integral_finsetSum (fun k _ => hIQ N k),
      ← intervalIntegral.integral_add (hIP N) (hIQsum N)]
    exact generalWeakCutoff_integral Pr Ra v F hF i a b ha hab ψ N
  have hLimit := hP.add (tendsto_finsetSum (Finset.univ : Finset (Fin 5)) (fun k _ => hQ k))
  simp only [hNP] at hLimit
  have hZero := tendsto_nhds_unique hLimit tendsto_const_nhds
  change (∫ t in a..b, p t + ∑ k : Fin 5, q t k) = 0
  rw [intervalIntegral.integral_add hp hqsum,
    intervalIntegral.integral_finsetSum (fun k _ => hq k)]
  exact hZero

/-- The nonseparable test identity as iterated physical integrals. The
vertical measure is normalized Haar measure on the period-two layer and
the horizontal measure is Lebesgue measure. -/
theorem rayleigh_continuous_layer_weak_nonseparable_integral (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → Layer) (F : X → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (i : Fin 4) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ψ : RayleighContinuousWeakTest Pr Ra i a b) :
    (∫ t in a..b,
      (∫ x : X, ∫ z : AddCircle (2 : ℝ),
        starRingEnd ℂ (v t.toNNReal i.castSucc x z) * ψ.timeDerivative t x z ∂ν ∂μH) +
      ∑ k : Fin 5, ∫ x : X, ∫ z : AddCircle (2 : ℝ),
        starRingEnd ℂ (v t.toNNReal k x z) * ψ.adjoint t k x z ∂ν ∂μH) = 0 := by
  simpa only [MeasureTheory.L2.inner_def, RCLike.inner_apply'] using
    rayleigh_continuous_layer_weak_nonseparable_test Pr Ra v F hF i a b ha hab ψ

open private verticalDerivativeCoeff from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousWeakDensityAssembly

/-- For physical periodic vertical profiles that may vary arbitrarily
with the horizontal point, the first two actual vertical derivatives
have the corresponding angular-frequency multipliers in every signed
horizontal slice. -/
theorem rayleigh_layer_vertical_derivative_symbols
    (u u₁ u₂ : Layer) (f g h : X → C(AddCircle (2 : ℝ), ℂ))
    (hf : ∀ᵐ x ∂μH, u x = ContinuousMap.toLp 2 ν ℂ (f x))
    (hg : ∀ᵐ x ∂μH, u₁ x = ContinuousMap.toLp 2 ν ℂ (g x))
    (hh : ∀ᵐ x ∂μH, u₂ x = ContinuousMap.toLp 2 ν ℂ (h x))
    (hfg : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => f x (y : AddCircle (2 : ℝ))) (g x (z : AddCircle (2 : ℝ))) z)
    (hgh : ∀ x : X, ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => g x (y : AddCircle (2 : ℝ))) (h x (z : AddCircle (2 : ℝ))) z)
    (j : ℤ) :
    let ω : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
    (rayleighLayerSlice j u₁ =ᵐ[μH] fun x => ω * rayleighLayerSlice j u x) ∧
      (rayleighLayerSlice j u₂ =ᵐ[μH] fun x => ω^2 * rayleighLayerSlice j u x) := by
  let B := AddCircle.fourierBasis (T := (2 : ℝ))
  let ω : ℂ := (Real.pi : ℂ) * Complex.I * (j : ℂ)
  have hSlice (w : Layer) (p : X → C(AddCircle (2 : ℝ), ℂ))
      (hp : ∀ᵐ x ∂μH, w x = ContinuousMap.toLp 2 ν ℂ (p x)) :
      rayleighLayerSlice j w =ᵐ[μH] fun x => AddCircle.fourierCoeff (p x) j := by
    filter_upwards [generalLayerSlice_ae j w, hp] with x hSlice hx
    change rayleighLayerSlice j w x = ⟪B j, w x⟫_ℂ at hSlice
    rw [hSlice, hx, ← B.repr_apply_apply, AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp]
  constructor
  · change rayleighLayerSlice j u₁ =ᵐ[μH] fun x => ω * rayleighLayerSlice j u x
    filter_upwards [hSlice u f hf, hSlice u₁ g hg] with x hF hG
    change rayleighLayerSlice j u₁ x = ω * rayleighLayerSlice j u x
    rw [hF, hG]
    exact verticalDerivativeCoeff (f x) (g x) (hfg x) j
  · change rayleighLayerSlice j u₂ =ᵐ[μH] fun x => ω^2 * rayleighLayerSlice j u x
    filter_upwards [hSlice u f hf, hSlice u₂ h hh] with x hF hH
    change rayleighLayerSlice j u₂ x = ω^2 * rayleighLayerSlice j u x
    rw [hF, hH, verticalDerivativeCoeff (g x) (h x) (hgh x), verticalDerivativeCoeff (f x) (g x) (hfg x)]
    change ω * (ω * _) = ω^2 * _
    rw [pow_two]
    exact (mul_assoc _ _ _).symm

end Coelestis.ContinuumMechanics
