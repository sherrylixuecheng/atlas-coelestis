import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EL-64 · Lorentz reciprocity under a Silver–Müller condition, by a smooth radial cutoff (part of EL-45)

Statements, setting, assumptions and what is not covered:
`CoelestisStatements/Electromagnetism/SilverMuellerCutoffReciprocity.lean`.

**Proof sketch.** Cutoff lemma: let `χ(t) = smoothTransition ((4 − t)/3)` (equal to `1` for
`t ≤ 1`, to `0` for `t ≥ 4`) and `φ_R(x) = χ(‖x‖²/R²)`, a `C¹` compactly supported function. For
each coordinate, Mathlib's whole-space integration by parts
(`integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`) gives
`∫ φ_R ∇ · F = −∫ ∇φ_R · F`. By the chain rule `∇φ_R · F = χ'(‖x‖²/R²) (2‖x‖/R²) (x̂ · F)`,
which vanishes off the shell `R ≤ ‖x‖ ≤ 2R` and is bounded there by `(4K/R) |x̂ · F|` with
`K = sup |χ'|`. Once `R` exceeds the support radius of `∇ · F`, `φ_R ∇ · F = ∇ · F`, so
`|∫ ∇ · F| ≤ 4K R⁻¹ ∫_{shell} |x̂ · F| → 0`.
Silver–Müller cancellation: by the cyclic triple product, `n · (e₁ × h₂) = e₁ · (h₂ × n)`, so
`b n · (e₁ × h₂) = a e₁ · e₂ − e₁ · r₂`; the symmetric term `a e₁ · e₂` cancels in the
antisymmetric combination. Reciprocity: Young's inequality `uv ≤ (t/2)u² + v²/(2t)` bounds the
shell average of `|x̂ · (E₁ × H₂ − E₂ × H₁)|` by `(3/‖b‖)(t C + (shell residual averages)/(2t))`;
choosing `t` small and then `R` large makes it arbitrarily small, and the cutoff lemma applies to
the flux, whose divergence `E₂ · J₁ − E₁ · J₂` has compact support. The pointwise condition gives
the `L²` one because the shell lies in the ball of radius `2R`, of volume `(2R)³` times that of the
unit ball.

Catalogue id EL-64 (part of EL-45).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix

namespace Coelestis.Electromagnetism

/-- Physical space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Partial derivative `∂ᵢ F_j` at `x` of a complex vector field `F : ℝ³ → ℂ³`. -/
noncomputable def cutoffPartial (F : R3 → Fin 3 → ℂ) (i j : Fin 3) (x : R3) : ℂ :=
  fderiv ℝ (fun y => F y j) x (EuclideanSpace.single i 1)

/-- Divergence `∇ · F = ∑ᵢ ∂ᵢFᵢ` of a complex vector field. -/
noncomputable def cutoffDiv (F : R3 → Fin 3 → ℂ) (x : R3) : ℂ :=
  ∑ i, cutoffPartial F i i x

/-- The complexified unit radial vector `x̂ = x/‖x‖` (equal to `0` at the origin). -/
noncomputable def radialUnitC (x : R3) : Fin 3 → ℂ :=
  fun i => ((x i / ‖x‖ : ℝ) : ℂ)

/-- The radial shell `{x | R ≤ ‖x‖ ≤ 2R}`. -/
def radialShell (R : ℝ) : Set R3 :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}

/-- The Silver–Müller residual `r = a E − b (H × x̂)`; in vacuum `a = √ε₀`, `b = √μ₀`. -/
noncomputable def silverMuellerResidual (a b : ℂ) (E H : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  a • E x - b • (H x ⨯₃ radialUnitC x)

/-- The reciprocity flux `E₁ × H₂ − E₂ × H₁`. -/
def reciprocityFluxSM (E₁ H₁ E₂ H₂ : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  E₁ x ⨯₃ H₂ x - E₂ x ⨯₃ H₁ x

/-- Silver–Müller cancellation, exact form. For any vectors `n`, `e₁`, `h₁`, `e₂`, `h₂` and
constants `a`, `b`, with residuals `rᵢ = a eᵢ − b (hᵢ × n)`:
`b (n · (e₁ × h₂ − e₂ × h₁)) = e₂ · r₁ − e₁ · r₂`. -/
theorem silverMueller_flux_identity (a b : ℂ) (n e₁ h₁ e₂ h₂ : Fin 3 → ℂ) :
    b * (n ⬝ᵥ (e₁ ⨯₃ h₂ - e₂ ⨯₃ h₁)) =
      e₂ ⬝ᵥ (a • e₁ - b • (h₁ ⨯₃ n)) - e₁ ⬝ᵥ (a • e₂ - b • (h₂ ⨯₃ n)) := by
  sorry

/-- Silver–Müller cancellation, bound form (sup norm on `ℂ³`):
`‖b‖ ‖n · (e₁ × h₂ − e₂ × h₁)‖ ≤ 3 (‖e₂‖ ‖r₁‖ + ‖e₁‖ ‖r₂‖)`. -/
theorem silverMueller_flux_bound (a b : ℂ) (n e₁ h₁ e₂ h₂ : Fin 3 → ℂ) :
    ‖b‖ * ‖n ⬝ᵥ (e₁ ⨯₃ h₂ - e₂ ⨯₃ h₁)‖ ≤
      3 * (‖e₂‖ * ‖a • e₁ - b • (h₁ ⨯₃ n)‖ + ‖e₁‖ * ‖a • e₂ - b • (h₂ ⨯₃ n)‖) := by
  sorry

/-- The cutoff profile `χ(t) = smoothTransition ((4 − t)/3)`. -/
noncomputable def cutoffProfile (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

/-- The radial cutoff `φ_R(x) = χ(‖x‖²/R²)`. -/
noncomputable def radialCutoff (R : ℝ) (x : R3) : ℝ := cutoffProfile (‖x‖ ^ 2 / R ^ 2)

lemma contDiff_radialCutoff (R : ℝ) : ContDiff ℝ 1 (radialCutoff R) := by
  sorry

lemma radialCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) : radialCutoff R x = 1 := by
  sorry

lemma radialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    radialCutoff R x = 0 := by
  sorry

lemma hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (radialCutoff R) := by
  sorry

lemma isCompact_radialShell (R : ℝ) : IsCompact (radialShell R) := by
  sorry

lemma measurableSet_radialShell (R : ℝ) : MeasurableSet (radialShell R) := by
  sorry

lemma norm_sum_fderiv_radialCutoff_le {R K : ℝ} (hR : 0 < R)
    (hK : ∀ t, |deriv cutoffProfile t| ≤ K) (F : R3 → Fin 3 → ℂ) (x : R3) :
    ‖∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i‖ ≤
      (radialShell R).indicator (fun x => 4 * K * R⁻¹ * ‖radialUnitC x ⬝ᵥ F x‖) x := by
  sorry


lemma integral_radialCutoff_mul_div {R : ℝ} (hR : 0 < R) (F : R3 → Fin 3 → ℂ)
    (hF : ContDiff ℝ 1 F) :
    ∫ x, radialCutoff R x • cutoffDiv F x =
      -∫ x, ∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i := by
  sorry

/-- Abstract cutoff lemma. A `C¹` complex vector field on `ℝ³` whose divergence has compact
support and whose radial component has vanishing shell average,
`R⁻¹ ∫_{R ≤ ‖x‖ ≤ 2R} |x̂ · F| → 0`, has divergence integrating to zero. -/
theorem integral_div_eq_zero_of_shell_flux (F : R3 → Fin 3 → ℂ) (hF : ContDiff ℝ 1 F)
    (hDivSupport : HasCompactSupport (cutoffDiv F))
    (hShellFlux : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖)
      atTop (𝓝 0)) :
    ∫ x, cutoffDiv F x = 0 := by
  sorry


/-- EL-45 · Lorentz reciprocity under the shell-averaged Silver–Müller condition. If the local
reciprocity identity `∇ · (E₁ × H₂ − E₂ × H₁) = E₂ · J₁ − E₁ · J₂` holds everywhere (EL-22.2), the
fields are `C¹`, the sources have compact support, both residuals `rᵢ = a Eᵢ − b (Hᵢ × x̂)` (with
`b ≠ 0`) satisfy `R⁻¹ ∫_{shell R} ‖rᵢ‖² → 0`, and the electric fields obey the shell energy bound
`R⁻¹ ∫_{shell R} ‖Eᵢ‖² ≤ C` for large `R`, then `∫ (E₁ · J₂ − E₂ · J₁) = 0`. -/
theorem lorentz_reciprocity_silver_mueller (a b : ℂ) (hb : b ≠ 0)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hLocal : ∀ x, cutoffDiv (reciprocityFluxSM E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x)
    (hSM₁ : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2)
      atTop (𝓝 0))
    (hSM₂ : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2)
      atTop (𝓝 0))
    (C : ℝ)
    (hEnergy₁ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₁ x‖ ^ 2 ≤ C)
    (hEnergy₂ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₂ x‖ ^ 2 ≤ C) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  sorry

/-- The pointwise Silver–Müller condition implies the shell-averaged `L²` form: if a
field `r` obeys `‖r x‖ ≤ δ R / R` on the shell of radius `R` for large `R`, with `δ R → 0`, then
`R⁻¹ ∫_{shell R} ‖r‖² → 0`. -/
theorem shell_sq_tendsto_zero_of_pointwise (r : R3 → Fin 3 → ℂ) (δ : ℝ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hPointwise : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖r x‖ ≤ δ R / R) :
    Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖r x‖ ^ 2) atTop (𝓝 0) := by
  sorry

/-- EL-45 · Lorentz reciprocity under the pointwise Silver–Müller condition
`‖rᵢ(x)‖ ≤ δ(R)/R` on the shell of radius `R`, `δ(R) → 0`, together with the shell energy bound. -/
theorem lorentz_reciprocity_silver_mueller_pointwise (a b : ℂ) (hb : b ≠ 0)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hLocal : ∀ x, cutoffDiv (reciprocityFluxSM E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x)
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hSM₁ : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ≤ δ R / R)
    (hSM₂ : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ≤ δ R / R)
    (C : ℝ)
    (hEnergy₁ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₁ x‖ ^ 2 ≤ C)
    (hEnergy₂ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₂ x‖ ^ 2 ≤ C) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  sorry

end Coelestis.Electromagnetism
