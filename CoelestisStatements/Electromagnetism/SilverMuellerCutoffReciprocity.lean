import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EL-46 · Lorentz reciprocity under a Silver–Müller condition, by a smooth radial cutoff (statement)

**Theory.** Lorentz reciprocity for radiating time-harmonic fields: if two field pairs
`(E₁, H₁)`, `(E₂, H₂)` with compactly supported sources `J₁`, `J₂` satisfy the local identity
`∇ · (E₁ × H₂ − E₂ × H₁) = E₂ · J₁ − E₁ · J₂` (EL-22.2, valid in a linear medium with symmetric
permittivity and permeability tensors) and both satisfy the Silver–Müller radiation condition at
infinity, then `∫ (E₁ · J₂ − E₂ · J₁) = 0`.

**Setting.** Physical space `ℝ³` (`EuclideanSpace ℝ (Fin 3)`, Lebesgue measure); complex phasor
vector fields `ℝ³ → (Fin 3 → ℂ)` with the bilinear dot product `⬝ᵥ` (no conjugation) and the cross
product `⨯₃`; `Fin 3 → ℂ` carries Mathlib's sup norm. The divergence is the sum of the coordinate
partials `∂ᵢFᵢ`. The unit radial vector `x̂ = x/‖x‖` (with `x̂ = 0` at the origin) is complexified.
The radial shell of radius `R` is `{x | R ≤ ‖x‖ ≤ 2R}`.

**Method: no surface integrals.** Instead of the divergence theorem on balls (missing from
Mathlib), the divergence is integrated against the smooth radial cutoff `χ(‖x‖²/R²)` with `χ = 1`
on `(-∞, 1]` and `χ = 0` on `[4, ∞)`. Whole-space integration by parts against this compactly
supported factor needs no boundary, and the gradient of the cutoff lives on the shell
`R ≤ ‖x‖ ≤ 2R` with size `O(1/R)`.

**Results.**
* `integral_div_eq_zero_of_shell_flux` (abstract cutoff lemma): a `C¹` field `F` whose divergence
  has compact support and whose radial component has vanishing shell average,
  `R⁻¹ ∫_{shell R} |x̂ · F| → 0`, has `∫ ∇ · F = 0`.
* `silverMueller_flux_identity` (pointwise algebra): with the residual `r = a E − b (H × n)` for any
  vector `n` and constants `a`, `b` (in vacuum `a = √ε₀`, `b = √μ₀`, `n = x̂`),
  `b · n · (E₁ × H₂ − E₂ × H₁) = E₂ · r₁ − E₁ · r₂`; the leading terms `a E₁ · E₂` cancel exactly.
* `silverMueller_flux_bound`: hence `‖b‖ ‖n · (E₁ × H₂ − E₂ × H₁)‖ ≤ 3 (‖E₂‖ ‖r₁‖ + ‖E₁‖ ‖r₂‖)`
  (the 3 comes from the sup norm on `ℂ³`).
* `lorentz_reciprocity_silver_mueller` (reciprocity): under the local identity, compactly supported
  sources, `C¹` fields, the shell-averaged `L²` Silver–Müller condition
  `R⁻¹ ∫_{shell R} ‖rᵢ‖² → 0` and the shell energy bound `R⁻¹ ∫_{shell R} ‖Eᵢ‖² ≤ C` (eventually),
  the reciprocity integral vanishes.
* `shell_sq_tendsto_zero_of_pointwise`: the classical pointwise form, `‖r(x)‖ ≤ δ(R)/R` on the
  shell with `δ(R) → 0`, implies the shell-averaged `L²` form.
* `lorentz_reciprocity_silver_mueller_pointwise`: reciprocity with the pointwise Silver–Müller
  condition and the shell energy bound.

**Assumptions, all explicit.** The local reciprocity identity is a hypothesis (it is EL-22.2 for
symmetric `ε`, `μ`; this file does not import EL-22). The Silver–Müller residual uses the vacuum
constants `a`, `b` everywhere; it is only constrained at large radii, where the medium is vacuum.
The shell energy bound `R⁻¹ ∫_{shell R} ‖Eᵢ‖² ≤ C` is assumed: it is weaker than a pointwise
`O(1/|x|)` decay of `E`.

**Not covered.** The derivation of the shell energy bound from the Silver–Müller condition and
the Poynting energy identity (the classical route, which also needs the energy balance in the
lossless exterior) is not done; this is the remaining gap. Weak solutions, non-`C¹` fields,
spherical surface integrals and the convergence of surface fluxes on balls are not formalized; the
time-harmonic Maxwell equations themselves enter only through the local identity.

Catalogue id EL-46.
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

/-- The cutoff profile `χ(t) = smoothTransition ((4 − t)/3)`. -/
noncomputable def cutoffProfile (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

/-- The radial cutoff `φ_R(x) = χ(‖x‖²/R²)`. -/
noncomputable def radialCutoff (R : ℝ) (x : R3) : ℝ := cutoffProfile (‖x‖ ^ 2 / R ^ 2)

/-- The Silver–Müller residual `r = a E − b (H × x̂)`; in vacuum `a = √ε₀`, `b = √μ₀`. -/
noncomputable def silverMuellerResidual (a b : ℂ) (E H : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  a • E x - b • (H x ⨯₃ radialUnitC x)

/-- The reciprocity flux `E₁ × H₂ − E₂ × H₁`. -/
def reciprocityFluxSM (E₁ H₁ E₂ H₂ : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  E₁ x ⨯₃ H₂ x - E₂ x ⨯₃ H₁ x

/-- Abstract cutoff lemma. A `C¹` complex vector field on `ℝ³` whose divergence has compact
support and whose radial component has vanishing shell average,
`R⁻¹ ∫_{R ≤ ‖x‖ ≤ 2R} |x̂ · F| → 0`, has divergence integrating to zero. -/
theorem integral_div_eq_zero_of_shell_flux (F : R3 → Fin 3 → ℂ) (hF : ContDiff ℝ 1 F)
    (hDivSupport : HasCompactSupport (cutoffDiv F))
    (hShellFlux : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖)
      atTop (𝓝 0)) :
    ∫ x, cutoffDiv F x = 0 := by
  sorry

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

/-- EL-46 · Lorentz reciprocity under the shell-averaged Silver–Müller condition. If the local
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

/-- EL-46 · Lorentz reciprocity under the pointwise Silver–Müller condition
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
