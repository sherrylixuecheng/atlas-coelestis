import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# BS-09 · Fourier kernel of a weak slowly varying scalar potential

In one dimension and in the cycles-frequency convention, the potential
`δ² V(δ x)` has Fourier kernel `δ (𝓕 V)(k / δ)` for `δ > 0`. The Haar
change of variables gives one inverse power of `δ`. For integrable `V`,
the kernel is continuous and bounded at every transfer by
`δ * ∫ x, ‖V x‖`. This supplies the scalar kernel scaling used by the
continuum-window residual estimate. The microscopic Bloch transform and
its band projection remain outside this step.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open FourierTransform MeasureTheory

namespace Coelestis.SolidElectronic

/-- A weak and slowly varying one-dimensional scalar potential. -/
noncomputable def effectiveMassSlowPotential (δ : ℝ) (V : ℝ → ℂ) (x : ℝ) : ℂ :=
  (δ ^ 2 : ℝ) • V (δ * x)

/-- Exact Fourier scaling and the associated uniform transfer bound. -/
theorem fourier_effectiveMassSlowPotential (δ : ℝ) (hδ : 0 < δ)
    (V : ℝ → ℂ) (hV : Integrable V) :
    (∀ k, (𝓕 (effectiveMassSlowPotential δ V)) k = δ • (𝓕 V) (k / δ)) ∧
    Continuous (𝓕 (effectiveMassSlowPotential δ V)) ∧
    (∀ k, ‖(𝓕 (effectiveMassSlowPotential δ V)) k‖ ≤ (∫ x, ‖V x‖) * δ) := by
  have hscale (k : ℝ) :
      (𝓕 (effectiveMassSlowPotential δ V)) k = δ • (𝓕 V) (k / δ) := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq]
    let F (y : ℝ) := Real.fourierChar (-(y * (k / δ))) • V y
    have hphase (x : ℝ) : δ * x * (k / δ) = x * k := by
      field_simp
    have hchange :
        (fun x => Real.fourierChar (-(x * k)) • effectiveMassSlowPotential δ V x) =
          fun x => (δ ^ 2 : ℝ) • F (δ * x) := by
      funext x
      dsimp only [effectiveMassSlowPotential, F]
      rw [hphase]
      exact smul_comm _ _ _
    rw [hchange, integral_smul, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hδ), smul_smul]
    congr 1
    field_simp
  refine ⟨hscale, ?_, ?_⟩
  · rw [show (𝓕 (effectiveMassSlowPotential δ V)) =
        fun k => δ • (𝓕 V) (k / δ) from funext hscale]
    have hContinuous : Continuous (𝓕 V) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hV
    exact (hContinuous.comp (continuous_id.div_const δ)).const_smul δ
  · intro k
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm V (k / δ)) hδ.le

end Coelestis.SolidElectronic
