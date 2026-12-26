import CoelestisStatements.AMOPhysics.HeliumVariationalCharge
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# AM-56 · One-electron integrals of the hydrogenic 1s trial orbital (statement)

**What changes against AM-56.** AM-56 (`HeliumVariationalCharge`) takes the trial energy
`ζ² − 2Zζ + (5/8)ζ` of the helium-like product state as a model input. Here the one-electron
parts of that expression are evaluated in `ℝ³`. For the 1s orbital
`ψ_ζ(x) = √(ζ³/π) e^{−ζ|x|}` with charge `ζ > 0` (Hartree units, infinite nuclear mass):
* `hydrogenic1s_normalized`: `∫ ψ_ζ² = 1`;
* `hydrogenic1s_nuclear`: the nuclear attraction is `∫ ψ_ζ² (−Z/|x|) = −Zζ`;
* `hydrogenic1s_kinetic`: the kinetic energy in quadratic-form (gradient) form is
  `½ ∫ |∇ψ_ζ|² = ζ²/2`;
* `helium_trial_energy_one_electron`: two electrons give `2(ζ²/2) + 2(−Zζ) = ζ² − 2Zζ`, the first
  two terms of the AM-56 trial energy. The electron-repulsion term `(5/8)ζ` is the remaining input.

**Setting.** Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure. The kinetic energy is
the quadratic form `½ ∫ |∇ψ|²` of `−½Δ`, which avoids the cusp of `ψ_ζ` at the nucleus. The
gradient is the Fréchet derivative, defined everywhere except the null set `{0}`.

**Proof sketch.** All three integrands are radial. Mathlib's polar formula
`∫ f(|x|) dx = 3 · vol(B₁) · ∫₀^∞ r² f(r) dr`, with `vol(B₁) = 4π/3`, reduces them to Euler
integrals `∫₀^∞ r^{a−1} e^{−2ζr} dr = Γ(a)/(2ζ)^a`. Away from the origin the norm has a derivative
of operator norm one, so `|∇ψ_ζ| = ζ ψ_ζ`.

**Not covered.** The electron-repulsion integral `∫∫ ψ_ζ(1)² ψ_ζ(2)²/|r₁ − r₂| = 5ζ/8` (Newton's
shell theorem and a double radial integral). Also not covered: the six-dimensional separation of
the product-state expectation into these one-electron pieces (Fubini with the normalization), and
the variational principle.

Catalogue id: AM-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Hydrogenic 1s orbital `ψ_ζ(x) = √(ζ³/π) e^{−ζ|x|}` with effective charge `ζ` in `ℝ³`. -/
noncomputable def hydrogenic1s (ζ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(ζ ^ 3 / π) * Real.exp (-ζ * ‖x‖)

/-- **Normalization.** `∫ ψ_ζ² = 1` for `ζ > 0`. -/
theorem hydrogenic1s_normalized (ζ : ℝ) (hζ : 0 < ζ) :
    ∫ x, hydrogenic1s ζ x ^ 2 = 1 := by
  sorry

/-- **Nuclear attraction.** `∫ ψ_ζ² (−Z/|x|) = −Zζ` for `ζ > 0`. -/
theorem hydrogenic1s_nuclear (ζ Z : ℝ) (hζ : 0 < ζ) :
    ∫ x, hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖) = -Z * ζ := by
  sorry

/-- **Kinetic energy.** The quadratic form `½ ∫ |∇ψ_ζ|²` of `−½Δ` is `ζ²/2` for `ζ > 0`. -/
theorem hydrogenic1s_kinetic (ζ : ℝ) (hζ : 0 < ζ) :
    1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2 = ζ ^ 2 / 2 := by
  sorry

/-- **One-electron part of the helium trial energy.** Two electrons in `ψ_ζ` contribute kinetic
`2 · ζ²/2` and nuclear attraction `2 · (−Zζ)`. Adding the electron repulsion `(5/8)ζ` (an
input here) gives the AM-56 model energy `ζ² − 2Zζ + (5/8)ζ`. -/
theorem helium_trial_energy_one_electron (Z ζ : ℝ) (hζ : 0 < ζ) :
    2 * (1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2) +
        2 * (∫ x, hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖)) + 5 / 8 * ζ =
      heliumTrialEnergy Z ζ := by
  sorry

end Coelestis.AMOPhysics
