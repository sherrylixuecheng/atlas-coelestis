import CoelestisStatements.AMOPhysics.LinearStark
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# AM-04 · The hydrogen dipole matrix element ⟨2s|z|2p₀⟩ = −3a₀

Theory: in the linear Stark effect of hydrogen `n = 2` the only nonzero matrix element of `z`
within the level is `⟨2s|z|2p₀⟩ = −3a₀`. AM-04 takes this value as the entry of `starkZ`; here it
is computed from the hydrogen wavefunctions.

Setting and assumptions: Bohr radius `a₀ > 0` (`ha`). The hydrogen radial functions
`R₂₀(r) = (2√2 a₀^{3/2})⁻¹ (2 − r/a₀) e^{−r/2a₀}`, `R₂₁(r) = (2√6 a₀^{3/2})⁻¹ (r/a₀) e^{−r/2a₀}`
and spherical harmonics `Y₀₀ = 1/(2√π)`, `Y₁₀ = (√3/(2√π)) cos θ` are the standard (Condon–Shortley)
ones. In spherical coordinates `z = r cos θ` and `d³x = r² sin θ dr dθ dφ`, so the matrix element
separates as `(∫₀^∞ R₂₀ R₂₁ r³ dr) · (∫₀^π ∫₀^{2π} Y₀₀ cos θ Y₁₀ sin θ dφ dθ)`; this product is the
definition `hydrogenDipole2s2p0`. Version: the separated (radial × angular) form.
Proof sketch: the radial integrand is `(8√3 a₀³)⁻¹ ((2/a₀) r⁴ − r⁵/a₀²) e^{−r/a₀}`; Euler's integrals
`∫₀^∞ r^k e^{−r/a₀} dr = k! a₀^{k+1}` give `(48 − 120) a₀⁴/(8√3 a₀³) = −9a₀/√3`. The angular integral
is `(√3/2) ∫₀^π cos²θ sin θ dθ = (√3/2)(2/3) = √3/3`. The product is `−3a₀`.
Not covered: the three-dimensional integral over `ℝ³` itself (Fubini in spherical coordinates is
taken as the separation above), the selection rules for the other entries of `starkZ`, the
derivation of the radial functions from the Schrödinger equation (AM-02).
Catalogue id: AM-04 (proposed AM-04.7, AM-04.8). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Hydrogen radial function `R₂₀`. -/
noncomputable def hydrogenR20 (a r : ℝ) : ℝ :=
  1 / (2 * √2 * √a ^ 3) * (2 - r / a) * Real.exp (-(r / (2 * a)))

/-- Hydrogen radial function `R₂₁`. -/
noncomputable def hydrogenR21 (a r : ℝ) : ℝ :=
  1 / (2 * √6 * √a ^ 3) * (r / a) * Real.exp (-(r / (2 * a)))

/-- Spherical harmonic `Y₀₀`. -/
noncomputable def hydrogenY00 : ℝ := 1 / (2 * √π)

/-- Spherical harmonic `Y₁₀(θ)`. -/
noncomputable def hydrogenY10 (θ : ℝ) : ℝ := √3 / (2 * √π) * Real.cos θ

/-- Radial factor `∫₀^∞ R₂₀ R₂₁ r³ dr` of `⟨2s|z|2p₀⟩`. -/
noncomputable def dipoleRadial2s2p (a : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), hydrogenR20 a r * hydrogenR21 a r * r ^ 3

/-- Angular factor `∫₀^π ∫₀^{2π} Y₀₀ cos θ Y₁₀ sin θ dφ dθ` of `⟨2s|z|2p₀⟩`. -/
noncomputable def dipoleAngular : ℝ :=
  ∫ θ in (0 : ℝ)..π, 2 * π * (hydrogenY00 * Real.cos θ * hydrogenY10 θ) * Real.sin θ

/-- The matrix element `⟨2s|z|2p₀⟩` in separated spherical coordinates. -/
noncomputable def hydrogenDipole2s2p0 (a : ℝ) : ℝ := dipoleRadial2s2p a * dipoleAngular

/-- **Radial factor.** `∫₀^∞ R₂₀ R₂₁ r³ dr = −9a₀/√3`. -/
theorem dipoleRadial2s2p_eq {a : ℝ} (ha : 0 < a) :
    dipoleRadial2s2p a = -(9 * a / √3) := by
  sorry

/-- **Angular factor.** `∫₀^π ∫₀^{2π} Y₀₀ cos θ Y₁₀ sin θ dφ dθ = √3/3`. -/
theorem dipoleAngular_eq : dipoleAngular = √3 / 3 := by
  sorry

/-- **The dipole matrix element.** `⟨2s|z|2p₀⟩ = −3a₀`. -/
theorem hydrogenDipole2s2p0_eq {a : ℝ} (ha : 0 < a) : hydrogenDipole2s2p0 a = -3 * a := by
  sorry

/-- **AM-04's input is the computed matrix element.** The `(2s, 2p₀)` entry `−3a₀` of `starkZ` is
`⟨2s|z|2p₀⟩` computed from the hydrogen wavefunctions. -/
theorem starkZ_eq_hydrogenDipole {a : ℝ} (ha : 0 < a) :
    starkZ a 0 1 = (hydrogenDipole2s2p0 a : ℂ) ∧ starkZ a 1 0 = (hydrogenDipole2s2p0 a : ℂ) := by
  sorry

end Coelestis.AMOPhysics
