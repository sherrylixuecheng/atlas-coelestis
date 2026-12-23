import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# NP-29 · The Gamow peak of thermonuclear reaction rates

Theory: for charged-particle reactions in a plasma at temperature `T`, the integrand of the
thermally averaged rate is the product of the Maxwell–Boltzmann factor `exp(−E/kT)` and the
Coulomb-barrier penetration factor `exp(−√(E_G/E))`, with Gamow energy `E_G`. Their product
`f(E) = exp(−E/kT − √(E_G/E))` has a single sharp maximum, the Gamow peak, at
`E₀ = (√E_G kT/2)^{2/3}`; approximating the exponent by its second-order Taylor polynomial at
`E₀` gives a Gaussian of full `1/e` width `Δ = 4√(E₀kT/3)`.

Setting and assumptions: the integrand is taken as the model (definitions `gamowExponent`,
`gamowIntegrand`); the astrophysical `S` factor is treated as constant and omitted. Physical
assumptions are explicit hypotheses: `0 < kT` (`hTemp`) and `0 < E_G` (`hGamow`); energies are
`E > 0`.
Version: non-resonant rate, constant `S` factor, Gamow factor in the low-energy form
`exp(−√(E_G/E))`. Results: `E₀ > 0` is the unique strict global maximizer of `f` on `E > 0`;
the exponent has derivative `−1/kT + √E_G/(2E√E)` and second derivative
`−3√E_G/(4E²√E)`; at `E₀` the first vanishes and the second equals `−8/Δ²`, i.e. the Gaussian
`exp(−((E − E₀)/(Δ/2))²)` has the same curvature.
Proof sketch: with `x = √E`, `x₀ = √E₀` and `x₀³ = √E_G kT/2`,
`kT·x·(φ(E₀) − φ(E)) = x³ − 3x₀²x + 2x₀³ = (x − x₀)²(x + 2x₀) > 0` for `x ≠ x₀`.
Not covered: the rate integral itself or the accuracy of the Gaussian (saddle-point)
approximation, resonant reactions, electron screening, the energy dependence of `S`.
References: Gamow and Teller (1938), doi:10.1103/PhysRev.53.608; Bethe (1939),
doi:10.1103/PhysRev.55.434.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- Exponent of the Gamow integrand, `φ(E) = −E/kT − √(E_G/E)`. -/
noncomputable def gamowExponent (kT EG E : ℝ) : ℝ := -E / kT - Real.sqrt (EG / E)

/-- Gamow integrand `f(E) = exp(−E/kT − √(E_G/E))`. -/
noncomputable def gamowIntegrand (kT EG E : ℝ) : ℝ := Real.exp (gamowExponent kT EG E)

/-- Gamow peak energy `E₀ = (√E_G kT/2)^{2/3}`. -/
noncomputable def gamowPeakEnergy (kT EG : ℝ) : ℝ := (Real.sqrt EG * kT / 2) ^ ((2 : ℝ) / 3)

/-- Gaussian (full `1/e`) width of the Gamow peak, `Δ = 4√(E₀kT/3)`. -/
noncomputable def gamowPeakWidth (kT EG : ℝ) : ℝ :=
  4 * Real.sqrt (gamowPeakEnergy kT EG * kT / 3)

/-- The Gamow peak energy is positive. -/
theorem gamowPeakEnergy_pos {kT EG : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) :
    0 < gamowPeakEnergy kT EG := by
  sorry

/-- The Gamow peak: `E₀ = (√E_G kT/2)^{2/3}` is the unique strict maximizer of
`f(E) = exp(−E/kT − √(E_G/E))` on `E > 0`. -/
theorem gamow_peak_unique_max {kT EG E : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) (hE : 0 < E)
    (hNe : E ≠ gamowPeakEnergy kT EG) :
    gamowIntegrand kT EG E < gamowIntegrand kT EG (gamowPeakEnergy kT EG) := by
  sorry

/-- Derivative of the Gamow exponent: `φ'(E) = −1/kT + √E_G/(2E√E)` for `E > 0`. -/
theorem gamowExponent_hasDerivAt {kT EG E : ℝ} (hGamow : 0 < EG) (hE : 0 < E) :
    HasDerivAt (gamowExponent kT EG)
      (-1 / kT + Real.sqrt EG / (2 * E * Real.sqrt E)) E := by
  sorry

/-- Second derivative of the Gamow exponent: `φ''(E) = −3√E_G/(4E²√E)` for `E > 0`. -/
theorem gamowExponent_deriv_hasDerivAt {kT EG E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun y : ℝ => -1 / kT + Real.sqrt EG / (2 * y * Real.sqrt y))
      (-(3 * Real.sqrt EG) / (4 * E ^ 2 * Real.sqrt E)) E := by
  sorry

/-- At the Gamow peak the exponent is stationary, `φ'(E₀) = 0`, and its curvature is that of
the Gaussian of width `Δ = 4√(E₀kT/3)`: `φ''(E₀) = −8/Δ²`. -/
theorem gamow_peak_stationary_width {kT EG : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) :
    -1 / kT + Real.sqrt EG / (2 * gamowPeakEnergy kT EG * Real.sqrt (gamowPeakEnergy kT EG))
        = 0 ∧
      -(3 * Real.sqrt EG) /
          (4 * gamowPeakEnergy kT EG ^ 2 * Real.sqrt (gamowPeakEnergy kT EG))
        = -8 / gamowPeakWidth kT EG ^ 2 := by
  sorry

end Coelestis.NuclearPhysics
