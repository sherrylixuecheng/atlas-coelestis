import Coelestis.QuantumDynamics.FreeSchrodingerFlow
import Coelestis.QuantumDynamics.EgorovContinuumShear
import Mathlib.Analysis.Fourier.LpSpace

/-!
# QD-13 · Exact free Wigner transport on the line

For arbitrary Schwartz data, the native Fourier transform rotates the Wigner
function with the physical scaling 2πħ. The actual Fourier-multiplier free
flow therefore transports the Wigner function along the free characteristic
x − pt/m. On the native Hilbert space the same flow extends to a strongly
continuous unitary group.

The phase-space identity is pointwise for Schwartz data. The Hilbert-space
group acts on all square-integrable states and agrees with the given
Schwartz flow on the embedded Schwartz core. Throughout, ħ and m are positive.

Catalogue id: QD-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics SchwartzMap MeasureTheory InnerProductSpace Filter Topology ComplexConjugate
open scoped FourierTransform

namespace Coelestis.QuantumDynamics

private def freeWigner_phase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

private theorem freeWigner_phase_add (s t : ℝ) :
    freeWigner_phase s * freeWigner_phase t = freeWigner_phase (s + t) := by
  unfold freeWigner_phase
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

private def freeWigner_reflection (x k : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z => freeWigner_phase (4 * Real.pi * k * (z - x)))
    (wignerAffS (2 * x) (-1) (by norm_num) ψ)

private theorem freeWigner_modulation_temperate (x k : ℝ) :
    (fun z : ℝ => freeWigner_phase (4 * Real.pi * k * (z - x))).HasTemperateGrowth := by
  have hAffine : (fun z : ℝ => 4 * Real.pi * k * (z - x)).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hAffine

private theorem freeWigner_reflection_apply (x k : ℝ) (ψ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    freeWigner_reflection x k ψ z = freeWigner_phase (4 * Real.pi * k * (z - x)) * ψ (2 * x - z) := by
  rw [freeWigner_reflection, SchwartzMap.smulLeftCLM_apply_apply
    (freeWigner_modulation_temperate x k), smul_eq_mul, wignerAffS_apply]
  simp [sub_eq_add_neg]

private theorem freeWigner_fourier_apply (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕 ψ) ξ = ∫ z : ℝ, freeWigner_phase (-2 * Real.pi * (ξ * z)) * ψ z := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, freeWigner_phase]

private theorem freeWigner_integral_reflect (g : ℝ → ℂ) (a : ℝ) :
    (∫ z : ℝ, g (a - z)) = ∫ z : ℝ, g z := by
  calc
    _ = ∫ z : ℝ, g (a + -z) := by simp only [sub_eq_add_neg]
    _ = ∫ z : ℝ, g (a + z) := integral_neg_eq_self (fun z : ℝ => g (a + z)) volume
    _ = _ := integral_add_left_eq_self g a

private theorem freeWigner_fourier_reflection (x k : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    𝓕 (freeWigner_reflection x k ψ) = freeWigner_reflection k (-x) (𝓕 ψ) := by
  ext ξ
  rw [freeWigner_fourier_apply, freeWigner_reflection_apply, freeWigner_fourier_apply]
  let g := fun z : ℝ => freeWigner_phase (-2 * Real.pi * ((2 * k - ξ) * z)) * ψ z
  have hTerm (z : ℝ) :
      freeWigner_phase (-2 * Real.pi * (ξ * z)) * freeWigner_reflection x k ψ z =
        freeWigner_phase (4 * Real.pi * (-x) * (ξ - k)) * g (2 * x - z) := by
    rw [freeWigner_reflection_apply]
    dsimp only [g]
    simp only [← mul_assoc, freeWigner_phase_add]
    have hArg : -2 * Real.pi * ξ * z + 4 * Real.pi * k * (z - x) =
        4 * Real.pi * (-x) * (ξ - k) + -2 * Real.pi * (2 * k - ξ) * (2 * x - z) := by ring
    rw [hArg]
  have hInt :
      (∫ z : ℝ, freeWigner_phase (-2 * Real.pi * (ξ * z)) * freeWigner_reflection x k ψ z) =
        freeWigner_phase (4 * Real.pi * (-x) * (ξ - k)) * ∫ z : ℝ, g z := by
    calc
      _ = ∫ z : ℝ, freeWigner_phase (4 * Real.pi * (-x) * (ξ - k)) * g (2 * x - z) :=
        integral_congr_ae (ae_of_all volume hTerm)
      _ = _ := by rw [integral_const_mul, freeWigner_integral_reflect]
  exact hInt

private theorem freeWigner_schwartzIncl_fourier (ψ : 𝓢(ℝ, ℂ)) :
    𝓕 (OneDimension.HilbertSpace.schwartzIncl ψ) =
      OneDimension.HilbertSpace.schwartzIncl (𝓕 ψ) :=
  SchwartzMap.toLp_fourier_eq ψ

private theorem freeWigner_inner_pair (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x k : ℝ) :
    wigner ħ ψ x (2 * Real.pi * ħ * k) =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        (2 * inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
          (OneDimension.HilbertSpace.schwartzIncl (freeWigner_reflection x k ψ))) := by
  let g (z : ℝ) := conj (ψ z) * freeWigner_reflection x k ψ z
  have hTerm (y : ℝ) :
      wignerCorr ψ x y * Complex.exp (((((2 * Real.pi * ħ * k) * y / ħ : ℝ)) : ℂ) * Complex.I) =
        g (x + (1 / 2 : ℝ) * y) := by
    unfold wignerCorr
    dsimp only [g]
    rw [freeWigner_reflection_apply]
    have hRight : 2 * x - (x + (1 / 2 : ℝ) * y) = x - y / 2 := by ring
    have hLeft : x + (1 / 2 : ℝ) * y = x + y / 2 := by ring
    have hArg : (2 * Real.pi * ħ * k) * y / ħ =
        4 * Real.pi * k * (x + (1 / 2 : ℝ) * y - x) := by
      field_simp [hħ.ne']
      <;> ring
    rw [hArg, hRight, hLeft]
    unfold freeWigner_phase
    ring
  have hPull : (∫ y : ℝ, g (x + (1 / 2 : ℝ) * y)) = (2 : ℂ) * ∫ z : ℝ, g z := by
    rw [Measure.integral_comp_mul_left (fun z : ℝ => g (x + z)) (1 / 2),
      integral_add_left_eq_self]
    norm_num [Complex.real_smul]
  rw [wigner, OneDimension.HilbertSpace.schwartzIncl_inner]
  refine congrArg (fun v : ℂ => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * v) ?_
  exact (integral_congr_ae (ae_of_all volume hTerm)).trans hPull

/-- The native Fourier transform rotates the Wigner function in the dimensionless
coordinates (x,k), where physical momentum is 2πħ k. -/
theorem wigner_fourier_rotation (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x k : ℝ) :
    wigner ħ (𝓕 ψ) x (2 * Real.pi * ħ * k) =
      wigner ħ ψ (-k) (2 * Real.pi * ħ * x) := by
  rw [freeWigner_inner_pair ħ hħ, freeWigner_inner_pair ħ hħ]
  have hRot : 𝓕 (freeWigner_reflection (-k) x ψ) = freeWigner_reflection x k (𝓕 ψ) := by
    simpa only [neg_neg] using freeWigner_fourier_reflection (-k) x ψ
  rw [← hRot, ← freeWigner_schwartzIncl_fourier, ← freeWigner_schwartzIncl_fourier,
    MeasureTheory.Lp.inner_fourier_eq]

private def freeWigner_strength (ħ m t : ℝ) : ℝ :=
  -2 * ħ * (2 * Real.pi ^ 2 * ħ / m * t)

private theorem freeWigner_flow_frequency (ħ m t : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) :
    𝓕 (freeFlow ħ m t ψ) = continuumShearKick ħ (freeWigner_strength ħ m t) (𝓕 ψ) := by
  rw [freeFlow, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  unfold continuumShearKick continuumShearPhase
  rw [show -(freeWigner_strength ħ m t / (2 * ħ)) = 2 * Real.pi ^ 2 * ħ / m * t by
    unfold freeWigner_strength
    field_simp [hħ.ne']
    <;> ring]

/-- The actual free Schrödinger flow gives the exact classical free characteristic. -/
theorem wigner_free_flow_transport (ħ m : ℝ) (hħ : 0 < ħ) (hm : 0 < m)
    (ψ : 𝓢(ℝ, ℂ)) (t x p : ℝ) :
    wigner ħ (freeFlow ħ m t ψ) x p = wigner ħ ψ (x - (p / m) * t) p := by
  let k := p / (2 * Real.pi * ħ)
  let c := freeWigner_strength ħ m t
  have hπ : 2 * Real.pi * ħ ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) hħ).ne'
  have hp : 2 * Real.pi * ħ * k = p := by
    dsimp [k]
    field_simp [hπ]
  calc
    wigner ħ (freeFlow ħ m t ψ) x p =
        wigner ħ (𝓕 (freeFlow ħ m t ψ)) k (2 * Real.pi * ħ * (-x)) := by
      rw [wigner_fourier_rotation ħ hħ, neg_neg, hp]
    _ = wigner ħ (𝓕 ψ) k (2 * Real.pi * ħ * (-x) - c * k) := by
      rw [freeWigner_flow_frequency ħ m t hħ]
      exact egorov_continuum_shear_wigner ħ c hħ (𝓕 ψ) k (2 * Real.pi * ħ * (-x))
    _ = wigner ħ ψ (x - (p / m) * t) p := by
      have hRescale : 2 * Real.pi * ħ * (-x) - c * k =
          (2 * Real.pi * ħ) * (-x - c * k / (2 * Real.pi * ħ)) := by
        field_simp [hħ.ne', Real.pi_ne_zero]
        <;> ring
      have hChar : -(-x - c * k / (2 * Real.pi * ħ)) = x - (p / m) * t := by
        dsimp [c, freeWigner_strength, k]
        field_simp [hħ.ne', hm.ne', Real.pi_ne_zero]
        <;> ring
      rw [hRescale, wigner_fourier_rotation ħ hħ, hChar, hp]

private theorem freeWigner_flow_add (ħ m s t : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) :
    freeFlow ħ m (s + t) ψ = freeFlow ħ m s (freeFlow ħ m t ψ) := by
  apply (FourierTransform.fourierEquiv ℂ 𝓢(ℝ, ℂ)).injective
  change 𝓕 (freeFlow ħ m (s + t) ψ) = 𝓕 (freeFlow ħ m s (freeFlow ħ m t ψ))
  rw [freeWigner_flow_frequency ħ m (s + t) hħ, freeWigner_flow_frequency ħ m s hħ,
    freeWigner_flow_frequency ħ m t hħ]
  ext z
  simp only [(egorov_continuum_shear_unitary ħ _).1, ← mul_assoc, ← Complex.exp_add]
  have hArg : freeWigner_strength ħ m s * z ^ 2 / (2 * ħ) +
      freeWigner_strength ħ m t * z ^ 2 / (2 * ħ) =
        freeWigner_strength ħ m (s + t) * z ^ 2 / (2 * ħ) := by
    unfold freeWigner_strength
    ring
  rw [← mul_add, ← Complex.ofReal_add, hArg]

private theorem freeWigner_embedded_continuousAt (ħ m t : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    ContinuousAt (fun s => OneDimension.HilbertSpace.schwartzIncl (freeFlow ħ m s ψ)) t := by
  let J := OneDimension.HilbertSpace.schwartzIncl
  let v := ((Complex.I * (ħ : ℂ) / (2 * (m : ℂ))) •
    SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (freeFlow ħ m t ψ)))
  have hD : HasDerivAt (fun s => J (freeFlow ħ m s ψ)) (J v) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((J.continuous.tendsto v).comp (freeFlow_hasDeriv ħ m hm ψ t)).congr'
      (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, slope_def_module]
    rw [← map_sub]
    exact (J.restrictScalars ℝ).map_smul _ _
  exact hD.continuousAt

/-- The actual free flow has a strongly continuous native Hilbert-space unitary
group extension, with identity and composition on all Hilbert-space vectors. -/
theorem free_flow_native_unitary_group (ħ m : ℝ) (hħ : 0 < ħ) (hm : 0 < m) :
    ∃ U : ℝ → (OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace),
      (∀ t (ψ : 𝓢(ℝ, ℂ)), U t (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (freeFlow ħ m t ψ)) ∧
      U 0 = LinearIsometryEquiv.refl ℂ OneDimension.HilbertSpace ∧
      (∀ s t : ℝ, U (s + t) = (U t).trans (U s)) ∧
      ∀ v : OneDimension.HilbertSpace, Continuous (fun t : ℝ => U t v) := by
  choose V hV using (fun t : ℝ => (egorov_continuum_shear_unitary ħ (freeWigner_strength ħ m t)).2)
  let J := OneDimension.HilbertSpace.schwartzIncl
  let F := MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
  let U (t : ℝ) := (F.trans (V t)).trans F.symm
  have hIncl (ψ : 𝓢(ℝ, ℂ)) : F (J ψ) = J (𝓕 ψ) := freeWigner_schwartzIncl_fourier ψ
  have hOn (t : ℝ) (ψ : 𝓢(ℝ, ℂ)) : U t (J ψ) = J (freeFlow ħ m t ψ) := by
    apply F.injective
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hIncl ψ, hIncl (freeFlow ħ m t ψ), (hV t).1, freeWigner_flow_frequency ħ m t hħ]
  have hDense : DenseRange J :=
    SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hExt (A B : OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace)
      (h : ∀ ψ : 𝓢(ℝ, ℂ), A (J ψ) = B (J ψ)) : A = B :=
    DFunLike.coe_injective (hDense.equalizer A.continuous B.continuous (funext h))
  refine ⟨U, hOn, ?_, ?_, ?_⟩
  · apply hExt
    intro ψ
    rw [hOn, freeFlow_zero]
    rfl
  · intro s t
    apply hExt
    intro ψ
    rw [hOn, LinearIsometryEquiv.trans_apply, hOn, hOn, freeWigner_flow_add ħ m s t hħ]
  · intro v
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨ψ, hψ⟩ := hDense.exists_dist_lt v (show 0 < ε / 3 by positivity)
    have hCont : ContinuousAt (fun s => U s (J ψ)) t := by
      simp_rw [hOn]
      exact freeWigner_embedded_continuousAt ħ m t hm.ne' ψ
    filter_upwards [Metric.continuousAt_iff'.mp hCont (ε / 3) (by positivity)] with s hs
    have hb := dist_triangle4 (U s v) (U s (J ψ)) (U t (J ψ)) (U t v)
    rw [(U s).dist_map, (U t).dist_map, dist_comm (J ψ) v] at hb
    linarith

end Coelestis.QuantumDynamics
