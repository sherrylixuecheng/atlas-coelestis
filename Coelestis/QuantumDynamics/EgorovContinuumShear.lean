import Coelestis.QuantumDynamics.FreeSchrodingerFlow
import Coelestis.QuantumDynamics.WignerSchwartz
import Physlib.QuantumMechanics.HilbertSpaces.OneDimension.SchwartzSubmodule
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QD-14 · Exact continuum Egorov covariance for a quadratic phase shear

For one position coordinate, ħ > 0, and real shear strength c, multiplication by
exp(i c x²/(2ħ)) preserves the Schwartz core and extends to a unitary on the
native space L²(ℝ). The native Wigner function moves under the classical
momentum shear, W_after(x,p) = W_before(x,p−cx). For Schwartz symbols, the
actual midpoint Weyl integral has exact conjugation by the same shear. Uniform
momentum-slice domination justifies the kernel and the action on every
Schwartz input.

The Weyl action is stated on Schwartz inputs with pointwise output. The
result is the exact quadratic phase step, with no semiclassical remainder.

Catalogue id: QD-14, continuum extension. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory SchwartzMap ComplexConjugate
open QuantumMechanics

namespace Coelestis.QuantumDynamics

/-- Positive quadratic phase implementing the momentum shear. -/
def continuumShearPhase (ħ c x : ℝ) : ℂ :=
  chirp (-(c / (2 * ħ))) x

/-- Multiplication by the physical phase on the Schwartz core. -/
def continuumShearKick (ħ c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (continuumShearPhase ħ c)

/-- The actual classical momentum shear on ℝ². -/
def continuumShearMap (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.2 + c * z.1)

/-- The momentum integral defining the midpoint Weyl kernel, before normalization. -/
def continuumWeylKernelIntegrand (ħ : ℝ) (a : ℝ × ℝ → ℂ) (x y p : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((x - y) * p / ħ : ℝ) : ℂ)) * a ((x + y) / 2, p)

/-- The physical position-space kernel of Weyl quantization. -/
def continuumWeylKernel (ħ : ℝ) (a : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ p : ℝ, continuumWeylKernelIntegrand ħ a x y p

/-- Position-space Weyl action on an actual Schwartz wavefunction. -/
def continuumWeylAction (ħ : ℝ) (a : ℝ × ℝ → ℂ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∫ y : ℝ, continuumWeylKernel ħ a x y * ψ y

open Complex InnerProductSpace

private theorem continuumShear_phase_exp (ħ c x : ℝ) :
    continuumShearPhase ħ c x = Complex.exp (Complex.I * ((c * x ^ 2 / (2 * ħ) : ℝ) : ℂ)) := by
  unfold continuumShearPhase chirp
  rw [show -(-(c / (2 * ħ)) * x ^ 2) = c * x ^ 2 / (2 * ħ) by ring]

private theorem continuumShear_kick_apply (ħ c : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    continuumShearKick ħ c ψ x = continuumShearPhase ħ c x * ψ x := by
  have hPhase : (continuumShearPhase ħ c).HasTemperateGrowth :=
    chirp_hasTemperateGrowth (-(c / (2 * ħ)))
  rw [continuumShearKick, SchwartzMap.smulLeftCLM_apply_apply hPhase, smul_eq_mul]

private theorem continuumShear_phase_pair (ħ c x y : ℝ) :
    conj (continuumShearPhase ħ c x) * continuumShearPhase ħ c y =
      Complex.exp (Complex.I * ((c * (y ^ 2 - x ^ 2) / (2 * ħ) : ℝ) : ℂ)) := by
  simp only [continuumShear_phase_exp, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem continuumShear_phase_norm (ħ c x : ℝ) : ‖continuumShearPhase ħ c x‖ = 1 := by
  rw [continuumShear_phase_exp, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem continuumShear_kick_inverse (ħ c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    continuumShearKick ħ (-c) (continuumShearKick ħ c ψ) = ψ := by
  ext x
  simp only [continuumShear_kick_apply, continuumShear_phase_exp, ← mul_assoc, ← Complex.exp_add]
  rw [show Complex.I * (((-c) * x ^ 2 / (2 * ħ) : ℝ) : ℂ) +
      Complex.I * ((c * x ^ 2 / (2 * ħ) : ℝ) : ℂ) = 0 by
    push_cast
    ring, Complex.exp_zero, one_mul]

private theorem continuumShear_kick_inner (ħ c : ℝ) (ψ φ : 𝓢(ℝ, ℂ)) :
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl (continuumShearKick ħ c ψ))
      (OneDimension.HilbertSpace.schwartzIncl (continuumShearKick ħ c φ)) =
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ) (OneDimension.HilbertSpace.schwartzIncl φ) := by
  rw [OneDimension.HilbertSpace.schwartzIncl_inner, OneDimension.HilbertSpace.schwartzIncl_inner]
  apply integral_congr_ae
  filter_upwards with x
  simp only [continuumShear_kick_apply, map_mul]
  have hPhase : conj (continuumShearPhase ħ c x) * continuumShearPhase ħ c x = 1 := by
    rw [continuumShear_phase_pair]
    simp
  calc
    _ = (conj (continuumShearPhase ħ c x) * continuumShearPhase ħ c x) *
        (conj (ψ x) * φ x) := by ring
    _ = _ := by rw [hPhase, one_mul]

/-- The actual core multiplier and its global unitary extension with inverse shear. -/
theorem egorov_continuum_shear_unitary (ħ c : ℝ) :
    (∀ (ψ : 𝓢(ℝ, ℂ)) (x : ℝ), continuumShearKick ħ c ψ x =
      Complex.exp (Complex.I * ((c * x ^ 2 / (2 * ħ) : ℝ) : ℂ)) * ψ x) ∧
    ∃ U : OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace,
      (∀ ψ : 𝓢(ℝ, ℂ), U (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (continuumShearKick ħ c ψ)) ∧
      (∀ ψ : 𝓢(ℝ, ℂ), U.symm (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (continuumShearKick ħ (-c) ψ)) := by
  let S : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { (continuumShearKick ħ c).toLinearMap with
      invFun := continuumShearKick ħ (-c)
      left_inv := continuumShear_kick_inverse ħ c
      right_inv := by
        intro ψ
        change continuumShearKick ħ c (continuumShearKick ħ (-c) ψ) = ψ
        simpa only [neg_neg] using continuumShear_kick_inverse ħ (-c) ψ }
  let J := OneDimension.HilbertSpace.schwartzIncl.toLinearMap
  have hDense : DenseRange J :=
    SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hNorm (ψ : 𝓢(ℝ, ℂ)) : ‖J (S ψ)‖ = ‖J ψ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (continuumShear_kick_inner ħ c ψ ψ)
  let U := S.extendOfIsometry J J hDense hDense hNorm
  have hF (ψ : 𝓢(ℝ, ℂ)) : U (J ψ) = J (S ψ) := by
    change (S.extendOfIsometry J J hDense hDense hNorm) (J ψ) = J (S ψ)
    rw [LinearEquiv.extendOfIsometry_apply]
    exact LinearMap.extendOfNorm_eq hDense ⟨1, fun χ => by
      change ‖J (S χ)‖ ≤ 1 * ‖J χ‖
      rw [hNorm, one_mul]⟩ ψ
  refine ⟨?_, U, hF, ?_⟩
  · intro ψ x
    rw [continuumShear_kick_apply, continuumShear_phase_exp]
  · intro ψ
    apply U.injective
    rw [U.apply_symm_apply]
    have h := hF (continuumShearKick ħ (-c) ψ)
    change U (J (continuumShearKick ħ (-c) ψ)) =
      J (continuumShearKick ħ c (continuumShearKick ħ (-c) ψ)) at h
    rw [show continuumShearKick ħ c (continuumShearKick ħ (-c) ψ) = ψ from
      by simpa only [neg_neg] using continuumShear_kick_inverse ħ (-c) ψ] at h
    exact h.symm

set_option maxHeartbeats 500000 in
/-- The native Wigner function transforms by the inverse physical momentum shear. -/
theorem egorov_continuum_shear_wigner (ħ c : ℝ) (hħ : 0 < ħ)
    (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (continuumShearKick ħ c ψ) x p = wigner ħ ψ x (p - c * x) := by
  unfold wigner
  refine congrArg (fun v : ℂ => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * v) ?_
  apply integral_congr_ae
  filter_upwards with y
  simp only [wignerCorr, continuumShear_kick_apply, map_mul]
  calc
    _ = (conj (ψ (x + y / 2)) * ψ (x - y / 2)) *
        ((conj (continuumShearPhase ħ c (x + y / 2)) *
          continuumShearPhase ħ c (x - y / 2)) *
            Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by
      rw [continuumShear_phase_pair, mul_comm (((p * y / ħ : ℝ) : ℂ)) Complex.I,
        ← Complex.exp_add]
      have hArg : c * ((x - y / 2) ^ 2 - (x + y / 2) ^ 2) / (2 * ħ) + p * y / ħ =
          (p - c * x) * y / ħ := by
        field_simp [hħ.ne']
        <;> ring
      rw [← mul_add, ← Complex.ofReal_add, hArg]
      rw [mul_comm Complex.I]

private theorem continuumWeyl_integrand_continuous (ħ : ℝ) (a : 𝓢(ℝ × ℝ, ℂ)) (x : ℝ) :
    Continuous (fun z : ℝ × ℝ => continuumWeylKernelIntegrand ħ a x z.1 z.2) := by
  have hPhase : Continuous (fun z : ℝ × ℝ =>
      Complex.exp (Complex.I * (((x - z.1) * z.2 / ħ : ℝ) : ℂ))) := by fun_prop
  have hMap : Continuous (fun z : ℝ × ℝ => ((x + z.1) / 2, z.2)) := by fun_prop
  exact hPhase.mul (a.continuous.comp hMap)

set_option maxHeartbeats 500000 in
private theorem continuumWeyl_uniform_bound (ħ : ℝ) (a : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x y : ℝ, Integrable (continuumWeylKernelIntegrand ħ a x y)) ∧
      ∀ x y : ℝ, ‖continuumWeylKernel ħ a x y‖ ≤ M := by
  obtain ⟨A, hA, hAdecay⟩ := a.decay 0 0
  obtain ⟨B, hB, hBdecay⟩ := a.decay 2 0
  let F (p : ℝ) := (A + B) * (1 + p ^ 2)⁻¹
  have hFInt : Integrable F := integrable_inv_one_add_sq.const_mul (A + B)
  have hFNonneg (p : ℝ) : 0 ≤ F p :=
    mul_nonneg (add_nonneg hA.le hB.le) (inv_nonneg.mpr (by positivity))
  have hDom (x y p : ℝ) : ‖continuumWeylKernelIntegrand ħ a x y p‖ ≤ F p := by
    let z := ((x + y) / 2, p)
    have hA' : ‖a z‖ ≤ A := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using hAdecay z
    have hB' : ‖z‖ ^ 2 * ‖a z‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using hBdecay z
    have hP : |p| ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hP' : p ^ 2 * ‖a z‖ ≤ B := by
      rw [← sq_abs p]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg p) hP 2)
        (norm_nonneg _)).trans hB'
    rw [continuumWeylKernelIntegrand, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    change ‖a z‖ ≤ (A + B) * (1 + p ^ 2)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith only [hA', hP']
  have hInt (x y : ℝ) : Integrable (continuumWeylKernelIntegrand ħ a x y) := by
    have hy : Continuous (fun p : ℝ => (y, p)) := continuous_const.prodMk continuous_id
    have hf : Continuous (continuumWeylKernelIntegrand ħ a x y) := by
      simpa only [Function.comp_def] using (continuumWeyl_integrand_continuous ħ a x).comp hy
    exact hFInt.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall (hDom x y))
  refine ⟨‖((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹‖ * (∫ p, F p),
    mul_nonneg (norm_nonneg _) (integral_nonneg hFNonneg), hInt, ?_⟩
  intro x y
  rw [continuumWeylKernel, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hInt x y).norm hFInt (hDom x y))

private theorem continuumWeyl_translated_integrand (ħ c : ℝ) (hħ : 0 < ħ)
    (a : ℝ × ℝ → ℂ) (x y p : ℝ) :
    continuumWeylKernelIntegrand ħ (a ∘ continuumShearMap c) x y p =
      (conj (continuumShearPhase ħ c x) * continuumShearPhase ħ c y) *
        continuumWeylKernelIntegrand ħ a x y (p + c * ((x + y) / 2)) := by
  simp only [continuumWeylKernelIntegrand, continuumShearMap, Function.comp_apply, Prod.fst, Prod.snd]
  rw [continuumShear_phase_pair, ← mul_assoc, ← Complex.exp_add]
  have hArg : c * (y ^ 2 - x ^ 2) / (2 * ħ) +
      (x - y) * (p + c * ((x + y) / 2)) / ħ = (x - y) * p / ħ := by
    field_simp [hħ.ne']
    <;> ring
  rw [← mul_add, ← Complex.ofReal_add, hArg]

private theorem continuumWeyl_translate_integrable (f : ℝ → ℂ) (d : ℝ) (hf : Integrable f) :
    Integrable (fun p : ℝ => f (p + d)) := by
  have hShift : MeasurePreserving (fun p : ℝ => p + d) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume d
  change Integrable (f ∘ fun p : ℝ => p + d)
  exact hShift.integrable_comp_of_integrable hf

private theorem continuumWeyl_sheared_slice_integrable (ħ c : ℝ) (hħ : 0 < ħ)
    (a : ℝ × ℝ → ℂ) (x y : ℝ)
    (ha : Integrable (continuumWeylKernelIntegrand ħ a x y)) :
    Integrable (continuumWeylKernelIntegrand ħ (a ∘ continuumShearMap c) x y) := by
  let d := c * ((x + y) / 2)
  let C := conj (continuumShearPhase ħ c x) * continuumShearPhase ħ c y
  let f := continuumWeylKernelIntegrand ħ a x y
  have hTranslated := continuumWeyl_translate_integrable f d ha
  refine (hTranslated.const_mul C).congr ?_
  exact ae_of_all volume (fun p => (continuumWeyl_translated_integrand ħ c hħ a x y p).symm)

set_option maxHeartbeats 500000 in
private theorem continuumWeyl_sheared_kernel_eq (ħ c : ℝ) (hħ : 0 < ħ)
    (a : ℝ × ℝ → ℂ) (x y : ℝ) :
    continuumWeylKernel ħ (a ∘ continuumShearMap c) x y =
      conj (continuumShearPhase ħ c x) * continuumWeylKernel ħ a x y *
        continuumShearPhase ħ c y := by
  let d := c * ((x + y) / 2)
  let C := conj (continuumShearPhase ħ c x) * continuumShearPhase ħ c y
  let f := continuumWeylKernelIntegrand ħ a x y
  have hTerm :
      (∫ p : ℝ, continuumWeylKernelIntegrand ħ (a ∘ continuumShearMap c) x y p) =
        ∫ p : ℝ, C * f (p + d) := by
    apply integral_congr_ae
    exact ae_of_all volume (continuumWeyl_translated_integrand ħ c hħ a x y)
  have hShift : (∫ p : ℝ, f (p + d)) = ∫ p : ℝ, f p := integral_add_right_eq_self f d
  unfold continuumWeylKernel
  rw [hTerm, integral_const_mul, hShift]
  dsimp only [C, f]
  ring

/-- The kernel momentum integrals exist and transform by the two exact endpoint phases. -/
theorem egorov_continuum_shear_kernel (ħ c : ℝ) (hħ : 0 < ħ)
    (a : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    Integrable (continuumWeylKernelIntegrand ħ a x y) ∧
    Integrable (continuumWeylKernelIntegrand ħ (a ∘ continuumShearMap c) x y) ∧
    continuumWeylKernel ħ (a ∘ continuumShearMap c) x y =
      conj (continuumShearPhase ħ c x) * continuumWeylKernel ħ a x y *
        continuumShearPhase ħ c y := by
  obtain ⟨_, _, hInt, _⟩ := continuumWeyl_uniform_bound ħ a
  exact ⟨hInt x y, continuumWeyl_sheared_slice_integrable ħ c hħ a x y (hInt x y),
    continuumWeyl_sheared_kernel_eq ħ c hħ a x y⟩

set_option maxHeartbeats 500000 in
/-- Exact continuum Egorov conjugation, with absolutely convergent Weyl action on
every Schwartz input for both the original and the sheared symbol. -/
theorem egorov_continuum_shear_action (ħ c : ℝ) (hħ : 0 < ħ)
    (a : 𝓢(ℝ × ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun y : ℝ => continuumWeylKernel ħ a x y * (continuumShearKick ħ c ψ) y) ∧
    Integrable (fun y : ℝ => continuumWeylKernel ħ (a ∘ continuumShearMap c) x y * ψ y) ∧
    continuumWeylAction ħ (a ∘ continuumShearMap c) ψ x =
      conj (continuumShearPhase ħ c x) * continuumWeylAction ħ a (continuumShearKick ħ c ψ) x := by
  obtain ⟨M, hM, _, hBound⟩ := continuumWeyl_uniform_bound ħ a
  have hKernelSM : StronglyMeasurable (fun y : ℝ => continuumWeylKernel ħ a x y) := by
    have hF := (continuumWeyl_integrand_continuous ħ a x).stronglyMeasurable
    have hJ := hF.integral_prod_right' (ν := (volume : Measure ℝ))
    exact stronglyMeasurable_const.mul hJ
  have hKernelEq (y : ℝ) :=
    (egorov_continuum_shear_kernel ħ c hħ a x y).2.2
  have hPhase : Continuous (continuumShearPhase ħ c) := by
    change Continuous (fun y : ℝ => continuumShearPhase ħ c y)
    simp only [continuumShear_phase_exp]
    fun_prop
  have hKernelShearSM :
      StronglyMeasurable (fun y : ℝ => continuumWeylKernel ħ (a ∘ continuumShearMap c) x y) := by
    simp_rw [hKernelEq]
    exact (stronglyMeasurable_const.mul hKernelSM).mul hPhase.stronglyMeasurable
  have hKernelShearBound (y : ℝ) : ‖continuumWeylKernel ħ (a ∘ continuumShearMap c) x y‖ ≤ M := by
    rw [hKernelEq, norm_mul, norm_mul, Complex.norm_conj,
      continuumShear_phase_norm, continuumShear_phase_norm, one_mul, mul_one]
    exact hBound x y
  have hAction {G : ℝ → ℂ} (hG : StronglyMeasurable G) (hGbound : ∀ y, ‖G y‖ ≤ M)
      (φ : 𝓢(ℝ, ℂ)) : Integrable (fun y => G y * φ y) := by
    refine (φ.integrable.norm.const_mul M).mono'
      (hG.mul φ.continuous.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hGbound y) (norm_nonneg _)
  refine ⟨hAction hKernelSM (hBound x) (continuumShearKick ħ c ψ),
    hAction hKernelShearSM hKernelShearBound ψ, ?_⟩
  unfold continuumWeylAction
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [hKernelEq, continuumShear_kick_apply]
  ring

end Coelestis.QuantumDynamics
