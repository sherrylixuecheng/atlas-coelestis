import CoelestisStatements.AMOPhysics.HeliumHydrogenicIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# AM-56 · Newton's shell theorem and the helium electron repulsion `5ζ/8` (statement)

**What changes against AM-56.** AM-56 (`HeliumVariationalCharge`) takes the trial energy
`ζ² − 2Zζ + (5/8)ζ` as a model input, and `HeliumHydrogenicIntegrals` derives its one-electron
part `ζ² − 2Zζ`. Here the remaining two-electron term is derived: for the hydrogenic 1s density
`ρ_ζ = ψ_ζ² = (ζ³/π) e^{−2ζ|x|}` in `ℝ³`,
`∫∫ ρ_ζ(x) ρ_ζ(y) / |x − y| dy dx = 5ζ/8` (Hartree units).

* `coulomb_angular_average`: the angular average of the Coulomb kernel, in the polar-angle form
  `∫₀^π sin θ / √(s² − 2sr cos θ + r²) dθ = 2 / max(s, r)` for `s ≥ 0`, `r > 0`, `s ≠ r`
  (Archimedes' hat-box reduction: averaged over the sphere `|y| = r`, `1/|x − y|` equals
  `1/max(|x|, r)`).
* `newton_shell_theorem`: Newton's shell theorem in `ℝ³` for any nonnegative measurable radial
  profile `f` (Lebesgue integrals, so no integrability hypothesis):
  `∫ f(|y|)/|x − y| dy = 4π ∫₀^∞ r² f(r) / max(|x|, r) dr`.
* `hydrogenic1s_potential`: the electrostatic potential of `ρ_ζ` at `x ≠ 0` is
  `1/|x| − (ζ + 1/|x|) e^{−2ζ|x|}`.
* `helium_electron_repulsion`: the iterated six-dimensional integral equals `5ζ/8`.
* `helium_trial_energy_derived`: with the one-electron integrals of `HeliumHydrogenicIntegrals`,
  the three expectation values of the product state add up to AM-56's `ζ² − 2Zζ + (5/8)ζ`.

**Setting.** Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; `ζ > 0`. In Lean
`1/0 = 0`; this only changes integrands on the null diagonal `x = y`. The repulsion is stated as
the iterated Bochner integral (first over `y`, then over `x`).

**Proof sketch.** A reflection moves `x` onto the first axis. Two applications of planar polar
coordinates (first in the two transverse coordinates, then in the (axial, cylindrical-radius)
half-plane) give spherical coordinates. The polar-angle integral has the antiderivative
`√(s² − 2sr cos θ + r²)/(sr)`. For `ρ_ζ` the radial integrals are elementary; the final integral
reduces to Euler integrals `∫₀^∞ r^k e^{−br} dr = k!/b^{k+1}`.

**Not covered.** The six-dimensional product-state reduction of `⟨H⟩` and the variational
principle (AM-56.3 keeps it as a hypothesis); integrals over the joint product measure on
`ℝ³ × ℝ³` (only the iterated form is stated); the sphere-measure form of the hat-box lemma.

Catalogue id: AM-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real
open scoped ENNReal

noncomputable def aer_coord3 : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

/-- **Angular average of the Coulomb kernel (interval form).** For `s ≥ 0`, `r > 0`, `s ≠ r`,
`∫₀^π sin θ / √(s² − 2sr cos θ + r²) dθ = 2 / max s r`. -/
theorem coulomb_angular_average (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) (hsr : s ≠ r) :
    ∫ θ in (0 : ℝ)..π, sin θ / √(s ^ 2 - 2 * s * (r * cos θ) + r ^ 2) = 2 / max s r := by
  sorry

/-- **Newton's shell theorem in `ℝ³` (Lebesgue form).** For a nonnegative measurable radial
profile `f` and any point `x`, `∫ f(|y|)/|x − y| dy = 4π ∫₀^∞ r² f(r) / max(|x|, r) dr`. -/
theorem newton_shell_theorem (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y, ENNReal.ofReal (f ‖y‖ / ‖x - y‖) =
      ENNReal.ofReal (4 * π) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * f r / max ‖x‖ r) := by
  sorry

/-- **Potential of the hydrogenic 1s density.** For `ζ > 0` and `x ≠ 0`,
`∫ ψ_ζ(y)² / |x − y| dy = 1/|x| − (ζ + 1/|x|) e^{−2ζ|x|}`. -/
theorem hydrogenic1s_potential (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) :
    ∫ y, hydrogenic1s ζ y ^ 2 / ‖x - y‖ =
      1 / ‖x‖ - (ζ + 1 / ‖x‖) * Real.exp (-(2 * ζ * ‖x‖)) := by
  sorry

/-- **Electron repulsion of the helium 1s² trial state.** For `ζ > 0`,
`∫∫ ψ_ζ(x)² ψ_ζ(y)² / |x − y| dy dx = 5ζ/8` (iterated integral, Hartree units). -/
theorem helium_electron_repulsion (ζ : ℝ) (hζ : 0 < ζ) :
    ∫ x, ∫ y, hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖ = 5 / 8 * ζ := by
  sorry

/-- **The AM-56 trial energy, derived.** For `ζ > 0` the kinetic energy `2 · ½∫|∇ψ_ζ|²`, the
nuclear attraction `2 ∫ ψ_ζ² (−Z/|x|)` and the electron repulsion
`∫∫ ψ_ζ(x)² ψ_ζ(y)² / |x − y|` of the product state add up to the model energy
`heliumTrialEnergy Z ζ = ζ² − 2Zζ + (5/8)ζ`. -/
theorem helium_trial_energy_derived (Z ζ : ℝ) (hζ : 0 < ζ) :
    2 * (1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2) +
        2 * (∫ x, hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖)) +
        (∫ x, ∫ y, hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖) =
      heliumTrialEnergy Z ζ := by
  sorry

end Coelestis.AMOPhysics
