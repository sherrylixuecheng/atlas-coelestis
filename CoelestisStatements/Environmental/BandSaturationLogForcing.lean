import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# EG-08 · Logarithmic CO₂ forcing from band saturation with exponential wings

A single absorption band of a well-mixed greenhouse gas has the absorption coefficient

  `k(ν) = k₀ exp(−|ν − ν₀| / ℓ)`,  `k₀ > 0`, `ℓ > 0`,

(line centre `ν₀`, peak `k₀`, exponential wings of width `ℓ`). At absorber amount `C ≥ 0`
(column amount or mixing ratio times a fixed path) a frequency `ν` absorbs the fraction
`1 − exp(−C k(ν))` of the upwelling thermal radiation (Beer–Lambert), and the band absorption

  `A(C) = ∫_ℝ (1 − exp(−C k(ν))) dν`

is the model's radiative forcing up to a constant factor (flat Planck source across the band).
The logarithmic law is derived, not assumed: as the band centre saturates, only the wings, whose
width grows like `ℓ log C`, keep absorbing.

**Results.**
* `bandAbsorption_integrable`: the integrand is Lebesgue integrable, so `A(C)` is finite.
* `bandAbsorption_eq_integral`: for `C > 0`, `A(C) = 2ℓ ∫₀^{C k₀} (1 − e^{−u})/u du`
  (substitution `u = C k₀ exp(−|ν − ν₀|/ℓ)`; Lean's convention `x / 0 = 0` only touches the
  null point `u = 0`).
* `bandAbsorption_sub_log_tendsto`: `A(C) − 2ℓ log C` converges to a finite limit as `C → ∞`.
* `bandAbsorption_scale_tendsto`: for `s > 0`, `A(sC) − A(C) → 2ℓ log s`.
* `bandAbsorption_doubling_tendsto`: each doubling adds asymptotically the same `2ℓ log 2`.
* `saturatedWidth_eq`: for `C k₀ ≥ 1` the set of optically thick frequencies (`C k(ν) ≥ 1`)
  has Lebesgue measure exactly `2ℓ log(C k₀)`.

**Version.** One isolated band with an exact exponential-wing profile, a frequency-independent
Planck source and no overlap with other absorbers; the band absorption is integrated over all of
`ℝ`. Model inputs are the parameters `k₀`, `ℓ`, `ν₀`, `C` with explicit positivity hypotheses.

**Not covered:** the value of the limit (it equals `2ℓ (log k₀ + γ)` with Euler's constant `γ`,
not proved here); the Myhre et al. coefficient `α = 5.35 W m⁻²` and any numerical forcing; line-by-
line spectra, Lorentz or Voigt line shapes, band overlap with water vapour, the vertical
temperature structure and stratospheric adjustment; the linear-in-C weak-absorption regime as a
separate statement; and the temperature response `ΔT = λ ΔF`.

Proof sketch: translate to `ν₀` (`integral_sub_right_eq_self`) and fold the even profile onto
`(0, ∞)` (`integral_comp_abs`); the one-dimensional change of variables
`u = C k₀ e^{−x/ℓ}` maps `(0, ∞)` onto `(0, C k₀)` with `|du/dx| = u/ℓ`. For `a ≥ 1` split
`∫₀ᵃ (1 − e^{−u})/u = ∫₀¹ … + log a − ∫₁ᵃ e^{−u}/u`; the last integral converges as `a → ∞`
because `e^{−u}/u ≤ e^{−u}` is integrable on `(1, ∞)`. Scaling follows from `log(sC) = log s + log C`.
The saturated set is the closed ball of radius `ℓ log(C k₀)` about `ν₀`.

Catalogue id EG-08 (propositions from EG-08.4). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

namespace Coelestis.Environmental

/-- Exponential-wing absorption coefficient `k(ν) = k₀ exp(−|ν − ν₀| / ℓ)` of one band. -/
noncomputable def absorptionCoeff (k₀ ℓ ν₀ ν : ℝ) : ℝ := k₀ * Real.exp (-|ν - ν₀| / ℓ)

/-- Band absorption `A(C) = ∫ (1 − exp(−C k(ν))) dν` at absorber amount `C`. -/
noncomputable def bandAbsorption (k₀ ℓ ν₀ C : ℝ) : ℝ :=
  ∫ ν, (1 - Real.exp (-(C * absorptionCoeff k₀ ℓ ν₀ ν)))

/-- **Finiteness.** For `k₀, ℓ > 0` and `C ≥ 0` the absorbed fraction is integrable over all
frequencies, so the band absorption is a finite Lebesgue integral. -/
theorem bandAbsorption_integrable (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hC : 0 ≤ C) :
    Integrable (fun ν => 1 - Real.exp (-(C * absorptionCoeff k₀ ℓ ν₀ ν))) := by
  sorry

/-- **Band integral.** For `k₀, ℓ, C > 0`,
`A(C) = 2ℓ ∫₀^{C k₀} (1 − e^{−u})/u du`. -/
theorem bandAbsorption_eq_integral (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hC : 0 < C) :
    bandAbsorption k₀ ℓ ν₀ C = 2 * ℓ * ∫ u in (0 : ℝ)..C * k₀, (1 - Real.exp (-u)) / u := by
  sorry

/-- **Logarithmic law.** `A(C) − 2ℓ log C` has a finite limit as `C → ∞`. -/
theorem bandAbsorption_sub_log_tendsto (k₀ ℓ ν₀ : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) :
    ∃ L : ℝ, Tendsto (fun C => bandAbsorption k₀ ℓ ν₀ C - 2 * ℓ * Real.log C) atTop (𝓝 L) := by
  sorry

/-- **Equal ratios, equal increments.** For `s > 0`, `A(sC) − A(C) → 2ℓ log s` as `C → ∞`. -/
theorem bandAbsorption_scale_tendsto (k₀ ℓ ν₀ s : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hs : 0 < s) :
    Tendsto (fun C => bandAbsorption k₀ ℓ ν₀ (s * C) - bandAbsorption k₀ ℓ ν₀ C) atTop
      (𝓝 (2 * ℓ * Real.log s)) := by
  sorry

/-- **Doubling.** `A(2C) − A(C) → 2ℓ log 2` as `C → ∞`. -/
theorem bandAbsorption_doubling_tendsto (k₀ ℓ ν₀ : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) :
    Tendsto (fun C => bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C) atTop
      (𝓝 (2 * ℓ * Real.log 2)) := by
  sorry

/-- **Saturated width.** For `C k₀ ≥ 1` the frequencies with optical depth `C k(ν) ≥ 1` form a
set of Lebesgue measure `2ℓ log(C k₀)`. -/
theorem saturatedWidth_eq (k₀ ℓ ν₀ C : ℝ) (hℓ : 0 < ℓ) (hThick : 1 ≤ C * k₀) :
    volume {ν | 1 ≤ C * absorptionCoeff k₀ ℓ ν₀ ν} =
      ENNReal.ofReal (2 * (ℓ * Real.log (C * k₀))) := by
  sorry

end Coelestis.Environmental
