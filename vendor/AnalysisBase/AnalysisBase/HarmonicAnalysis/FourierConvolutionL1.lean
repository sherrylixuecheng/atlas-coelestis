import Mathlib.Analysis.Fourier.Convolution

/-! # Fourier transforms of `L¹` convolutions -/

namespace Real

open MeasureTheory Convolution FourierTransform

variable {E F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

open ContinuousLinearMap

/-- The Fourier transform of an `L¹` bilinear convolution is the bilinear map of the transforms.
Unlike Mathlib's pointwise theorem, joint `L¹` integrability replaces continuity of the inputs. -/
theorem fourier_bilin_convolution_eq_of_integrable
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[B] f₂) ξ = B (𝓕 f₁ ξ) (𝓕 f₂ ξ) := by
  have hswap : Integrable (fun p : E × E =>
      𝐞 (-inner ℝ p.1 ξ) • B (f₁ (p.1 - p.2)) (f₂ p.2)) (volume.prod volume) := by
    have hbase : Integrable (fun p : E × E => B (f₁ (p.1 - p.2)) (f₂ p.2))
        (volume.prod volume) := by
      simpa only [ContinuousLinearMap.flip_apply] using
        hf₂.convolution_integrand B.flip hf₁
    apply hbase.bdd_smul 1
    · fun_prop
    · filter_upwards with p
      rw [Circle.norm_coe]
  calc
    𝓕 (f₁ ⋆[B] f₂) ξ = 𝓕 (f₂ ⋆[B.flip] f₁) ξ := by rw [convolution_flip]
    _ = ∫ x, 𝐞 (-inner ℝ x ξ) • ∫ y, B (f₁ (x - y)) (f₂ y) := by rfl
    _ = ∫ x, ∫ y, 𝐞 (-inner ℝ x ξ) • B (f₁ (x - y)) (f₂ y) := by
      congr
      ext x
      simp_rw [Circle.smul_def, integral_smul]
    _ = ∫ y, ∫ x, 𝐞 (-inner ℝ x ξ) • B (f₁ (x - y)) (f₂ y) :=
      integral_integral_swap hswap
    _ = ∫ y, ∫ x, 𝐞 (-inner ℝ (y + x) ξ) • B (f₁ x) (f₂ y) := by
      congr
      ext y
      convert integral_sub_right_eq_self _ y (μ := volume)
      congr
      simp
    _ = ∫ y, ∫ x,
        𝐞 (-inner ℝ y ξ) • 𝐞 (-inner ℝ x ξ) • B (f₁ x) (f₂ y) := by
      congr
      ext y
      congr
      ext x
      rw [smul_smul, ← AddChar.map_add_eq_mul, inner_add_left]
      congr
      grind
    _ = ∫ y, (∫ x, B (𝐞 (-inner ℝ x ξ) • f₁ x))
        (𝐞 (-inner ℝ y ξ) • f₂ y) := by
      congr
      ext y
      simp_rw [Circle.smul_def, map_smul, MeasureTheory.integral_smul]
      congr
      rw [integral_apply ?_ (f₂ y)]
      · simp
      have h : Integrable (fun x => ‖B‖ * ‖f₁ x‖) := hf₁.norm.const_mul _
      apply h.mono (by fun_prop)
      filter_upwards with x
      rw [norm_smul, Circle.norm_coe, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg _))]
      exact le_opNorm B (f₁ x)
    _ = B (∫ x, 𝐞 (-inner ℝ x ξ) • f₁ x)
        (∫ y, 𝐞 (-inner ℝ y ξ) • f₂ y) := by
      rw [← integral_comp_comm _ (by simpa using hf₂),
        ← integral_comp_comm _ (by simpa using hf₁)]

/-- Scalar multiplication form of `fourier_bilin_convolution_eq_of_integrable`. -/
theorem fourier_mul_convolution_eq_of_integrable {f₁ f₂ : E → ℂ}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂) ξ = 𝓕 f₁ ξ * 𝓕 f₂ ξ :=
  fourier_bilin_convolution_eq_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hf₁ hf₂ ξ

end Real
