import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# RT-12 · Bell's tunnelling factor from the thermal average, and Wigner's correction

Bell's correction to classical transition-state theory for an ideal one-dimensional inverted
parabolic barrier. Energies `E` are measured from the barrier top, `β` is the inverse thermal
energy, `hbar` is the reduced Planck constant and `ωBarrier` is the positive magnitude of the
unstable angular frequency. The quantum transmission probability of the infinite inverted parabola,
`T(E) = 1 / (1 + exp(-2π E / (hbar ωBarrier)))` (Kemble), is an explicit hypothesis; its derivation
from the Schrödinger equation is not included.

The tunnelling correction `thermalTunnellingCorrection β T` is the Boltzmann-weighted transmission
`∫_ℝ T(E) e^{-βE} dE` divided by its classical value `∫_{E>0} e^{-βE} dE` for a unit step at the
barrier top. The results are:
* the thermal integral converges exactly above the crossover temperature, `β hbar ωBarrier < 2π`;
* there the correction equals Bell's factor `x / sin x`, with `x = β hbar ωBarrier / 2`;
* Bell's factor exceeds one for `0 < x < π`, and differs from Wigner's polynomial
  `1 + x² / 6 = 1 + (β hbar ωBarrier)² / 24` by a positive amount at most `x⁴ / 30` for
  `0 < x ≤ 1`; hence the same bounds hold for the thermal correction.

Proof sketch: with `a = 2π / (hbar ωBarrier)` and `s = β / a ∈ (0, 1)`, rescaling gives
`a ∫ T e^{-βE} dE = ∫ σ(t) e^{-st} dt`, where `σ` is the logistic function. The substitution
`y = σ(t)` turns this into the Beta integral `B(1 - s, s) = Γ(1 - s) Γ(s) = π / sin(π s)`.
The bounds on `x / sin x` come from the sine series.

Not covered: the scattering derivation of `T(E)`, truncated or anharmonic barriers, and Wigner's
`ħ²` correction for a general smooth barrier.
-/

namespace Coelestis.RateTheory

open MeasureTheory Set

/-- Bell's inverted-parabola TST multiplier on the physical branch `0 < x < π`. -/
noncomputable def bellParabolicFactor (x : ℝ) : ℝ := x / Real.sin x

/-- Wigner's leading parabolic-barrier correction, with `x = β ℏ ωBarrier / 2`. -/
noncomputable def wignerParabolicFactor (x : ℝ) : ℝ := 1 + x ^ 2 / 6

/-- The thermally averaged transmission `∫_ℝ T(E) e^{-βE} dE` divided by its classical value
`∫_{E>0} e^{-βE} dE` for a unit step at the barrier top. Energies are measured from the top. -/
noncomputable def thermalTunnellingCorrection (β : ℝ) (transmission : ℝ → ℝ) : ℝ :=
  (∫ E : ℝ, transmission E * Real.exp (-(β * E))) / ∫ E in Ioi (0 : ℝ), Real.exp (-(β * E))

/-- The Bell multiplier enhances the classical rate throughout its physical branch. -/
theorem one_lt_bellParabolicFactor (x : ℝ) (hx : 0 < x) (hCrossover : x < Real.pi) :
    1 < bellParabolicFactor x := by
  sorry

/-- The difference between Bell's factor and the Wigner approximation is bounded by a
quartic remainder on a high-temperature interval. -/
theorem bellParabolicFactor_sub_wigner_bounds (x : ℝ) (hx : 0 < x) (hxUpper : x ≤ 1) :
    0 < bellParabolicFactor x - wignerParabolicFactor x ∧
      bellParabolicFactor x - wignerParabolicFactor x ≤ x ^ 4 / 30 := by
  sorry

/-- The Boltzmann-weighted parabolic-barrier transmission is integrable exactly above the
crossover temperature `β hbar ωBarrier < 2π`. -/
theorem integrable_parabolicTransmission_iff {β hbar ωBarrier : ℝ} {transmission : ℝ → ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier))))) :
    Integrable (fun E => transmission E * Real.exp (-(β * E))) ↔
      β * hbar * ωBarrier < 2 * Real.pi := by
  sorry

/-- Bell's factor is the thermal average of the parabolic-barrier transmission:
the correction equals `x / sin x` with `x = β hbar ωBarrier / 2`. -/
theorem thermalTunnellingCorrection_parabolic {β hbar ωBarrier : ℝ} {transmission : ℝ → ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier)))))
    (hCrossover : β * hbar * ωBarrier < 2 * Real.pi) :
    thermalTunnellingCorrection β transmission =
      bellParabolicFactor (β * hbar * ωBarrier / 2) := by
  sorry

/-- Wigner's term is the leading high-temperature correction to the thermal average: for
`β hbar ωBarrier ≤ 2` the correction exceeds `1 + (β hbar ωBarrier)² / 24` by at most `x⁴ / 30`. -/
theorem thermalTunnellingCorrection_sub_wigner_bounds {β hbar ωBarrier : ℝ}
    {transmission : ℝ → ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier)))))
    (hHighTemperature : β * hbar * ωBarrier ≤ 2) :
    0 < thermalTunnellingCorrection β transmission -
        wignerParabolicFactor (β * hbar * ωBarrier / 2) ∧
      thermalTunnellingCorrection β transmission -
          wignerParabolicFactor (β * hbar * ωBarrier / 2) ≤
        (β * hbar * ωBarrier / 2) ^ 4 / 30 := by
  sorry

end Coelestis.RateTheory
