import CoelestisStatements.QuantumFieldTheory.UnruhAcceleratedTwoPointStrip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regulated Fourier detailed balance for the accelerated kernel (QF-24)

The complete rapidity kernel decays exponentially at both horizontal
ends, uniformly in the strip depth. Cauchy–Goursat shifts its weighted
Fourier integral between two interior horizontal contours. The exact
reversal of the two regulators then gives detailed balance with
effective strip depth `2π − 2ε` at finite regulator `ε`.
This is the dimensionless rapidity kernel. Passage to distributional
boundary Fourier transforms and physical detector normalization are
separate.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Fourier integral of the rapidity kernel on the horizontal line at
imaginary coordinate `y`, with the real Fourier phase. -/
noncomputable def unruhRapidityFourier (ω y : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * x) * unruhRapidityKernel ((x : ℂ) + y * I)

/-- Weighted Fourier contour integrals agree on any two interior
horizontal cuts of the rapidity strip. -/
theorem unruh_rapidity_fourier_contour_shift (ω l u : ℝ)
    (hl : -2 * Real.pi < l) (hu : u < 0) (hlu : l ≤ u) :
    (∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * ((x : ℂ) + l * I)) *
      unruhRapidityKernel ((x : ℂ) + l * I)) =
    (∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * ((x : ℂ) + u * I)) *
      unruhRapidityKernel ((x : ℂ) + u * I)) := by
  sorry

/-- Exact regulated detailed balance on opposite thermal strip cuts. -/
theorem unruh_rapidity_fourier_regulated_balance (ω ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi) :
    unruhRapidityFourier ω (-ε) =
      (Real.exp (-(2 * Real.pi - 2 * ε) * ω) : ℂ) * unruhRapidityFourier (-ω) (-ε) := by
  sorry

end Coelestis.QuantumFieldTheory
