import Coelestis.Electromagnetism.Reciprocity
import Coelestis.Electromagnetism.SilverMuellerCutoffReciprocity

/-!
# EL-72 (scoped result for EL-45) · Maxwell reciprocity with a Silver–Müller residual and electric far-field bound

Two time-harmonic Maxwell solutions have the same symmetric complex permittivity and
permeability tensors, continuously differentiable fields, and compactly supported sources.
In the vacuum interpretation of the radiation residual, the positive coefficients are
`a = √ε₀` and `b = √μ₀`. Both fields obey a uniform electric `O(1/R)` estimate on
`R ≤ ‖x‖ ≤ 2R`, and the Silver–Müller residual is `o(1/R)` on those shells.

The local Maxwell identity supplies the divergence in the cutoff theorem. The shell
volume is `O(R^3)`, so the electric estimate bounds the scaled shell energy. The
electric decay estimate is an explicit hypothesis.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Lorentz reciprocity from the time-harmonic Maxwell equations and specified
far-field estimates, using a smooth radial cutoff. -/
theorem lorentz_reciprocity_maxwell_of_silver_mueller_decay
    (ω a b : ℝ) (_ha : 0 < a) (hb : 0 < b)
    (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hFaraday₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hAmpere₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hFaraday₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hAmpere₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (A : ℝ) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hElectric : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖E₁ x‖ ≤ A / R ∧ ‖E₂ x‖ ≤ A / R)
    (hRadiation : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖silverMuellerResidual a b E₁ H₁ x‖ ≤ δ R / R ∧
      ‖silverMuellerResidual a b E₂ H₂ x‖ ≤ δ R / R) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  have hLocal (x : R3) :
      cutoffDiv (reciprocityFluxSM E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x := by
    simpa only [cutoffDiv, Fin.sum_univ_three, cutoffPartial, phasorDiv, phasorPartial,
      reciprocityFluxSM, reciprocityFlux] using
      (lorentz_reciprocity_local ω ε μ E₁ H₁ J₁ E₂ H₂ J₂ x (hε x) (hμ x)
        (hE₁.differentiable (by norm_num) x) (hH₁.differentiable (by norm_num) x)
        (hE₂.differentiable (by norm_num) x) (hH₂.differentiable (by norm_num) x)
        (hFaraday₁ x) (hAmpere₁ x) (hFaraday₂ x) (hAmpere₂ x))
  have hEnergy (E : R3 → Fin 3 → ℂ)
      (hE : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖E x‖ ≤ A / R) :
      ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E x‖ ^ 2 ≤
        8 * (volume : Measure R3).real (Metric.ball 0 1) * A ^ 2 := by
    filter_upwards [hE, eventually_gt_atTop (0 : ℝ)] with R hDecay hR
    have hsub : radialShell R ⊆ Metric.closedBall (0 : R3) (2 * R) :=
      fun x hx => mem_closedBall_zero_iff.2 hx.2
    have hfin : (volume : Measure R3) (radialShell R) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
    have hvol : (volume : Measure R3).real (radialShell R) ≤
        (2 * R) ^ 3 * (volume : Measure R3).real (Metric.ball 0 1) := by
      refine (measureReal_mono hsub measure_closedBall_lt_top.ne).trans_eq ?_
      rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
    have hIntegral : ∫ x in radialShell R, ‖E x‖ ^ 2 ≤
        (A / R) ^ 2 * (volume : Measure R3).real (radialShell R) := by
      refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hfin fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDecay x hx) 2
    calc
      _ ≤ R⁻¹ * ((A / R) ^ 2 * (volume : Measure R3).real (radialShell R)) :=
        mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr hR.le)
      _ ≤ R⁻¹ * ((A / R) ^ 2 * ((2 * R) ^ 3 * (volume : Measure R3).real (Metric.ball 0 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (sq_nonneg _))
          (inv_nonneg.mpr hR.le)
      _ = _ := by field_simp; ring
  exact lorentz_reciprocity_silver_mueller_pointwise a b (by exact_mod_cast hb.ne')
    E₁ H₁ J₁ E₂ H₂ J₂ hE₁ hH₁ hE₂ hH₂ hJ₁ hJ₂ hLocal δ hδ
    (hRadiation.mono fun R hR x hx => (hR x hx).1)
    (hRadiation.mono fun R hR x hx => (hR x hx).2) _
    (hEnergy E₁ (hElectric.mono fun R hR x hx => (hR x hx).1))
    (hEnergy E₂ (hElectric.mono fun R hR x hx => (hR x hx).2))

end Coelestis.Electromagnetism
