import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousEquationAssembly
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# FL-20 · Physical plate traces from mixed Fourier coefficients

For an actual doubled-layer field, absolute summability of the horizontal
integrals of the signed coefficients and their first vertical weights gives
a continuous physical representative with continuous normal derivative.
Odd coefficients give zero value at heights zero and one. Even coefficients
give zero normal derivative at both plates. The horizontal Fourier transform
is the Lebesgue-space Plancherel transform. For compatible $L^2$ data and
positive Prandtl number, the Cartesian evolution satisfies these hypotheses
at every positive time, including its vertical-constant shear sector.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal FourierTransform NNReal

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "μ" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => (AddCircle.haarAddCircle (T := (2 : ℝ)))

/-- An actual mixed-Fourier field with integrable coefficients and a summable
first vertical moment has a continuous, vertically C¹ physical representative.
The same representative supplies the plate conditions for either parity. -/
theorem rayleigh_continuous_mixed_plate_traces [Fact (0 < (2 : ℝ))]
    (f : RayleighContinuousLayer)
    (hIntegrable : ∀ j : ℤ, Integrable (fun ξ => rayleighLayerCoefficient f ξ j) μ)
    (hSummable : Summable (fun j : ℤ =>
      (1 + Real.pi * |(j : ℝ)|) * ∫ ξ, ‖rayleighLayerCoefficient f ξ j‖ ∂μ)) :
    ∃ (u : X → Circle₂ → ℂ) (D : X → ℝ → ℂ),
      Continuous (fun w : X × Circle₂ => u w.1 w.2) ∧
      Continuous (fun w : X × ℝ => D w.1 w.2) ∧
      (∀ᵐ x ∂μ, ∀ᵐ z ∂ν, f x z = u x z) ∧
      (∀ x z, HasDerivAt (fun y : ℝ => u x (y : Circle₂)) (D x z) z) ∧
      ((∀ᵐ ξ ∂μ, ∀ j : ℤ,
          rayleighLayerCoefficient f ξ (-j) = -rayleighLayerCoefficient f ξ j) →
        ∀ x, u x (0 : ℝ) = 0 ∧ u x (1 : ℝ) = 0) ∧
      ((∀ᵐ ξ ∂μ, ∀ j : ℤ,
          rayleighLayerCoefficient f ξ (-j) = rayleighLayerCoefficient f ξ j) →
        ∀ x, D x 0 = 0 ∧ D x 1 = 0) := by
  sorry

/-- Every positive time of the continuous-layer Fourier evolution has
actual continuous Cartesian representatives that satisfy the free plate
conditions. Horizontal velocity and pressure have zero normal derivative.
Vertical velocity and temperature have zero value at both plates. -/
theorem rayleigh_continuous_cartesian_layer_plate_traces [Fact (0 < (2 : ℝ))]
    (Pr Ra : ℝ) (hPr : 0 < Pr) (v₀ : Fin 4 → RayleighContinuousLayer)
    (hComp : RayleighCompatibleLayerData v₀)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (V : X → ℤ → ℝ → Fin 5 → ℂ)
    (hEvolution : RayleighContinuousFourierEvolution Pr Ra v V)
    (hInit : ∀ i : Fin 4, v 0 i.castSucc = v₀ i) :
    ∀ (t : ℝ≥0), 0 < t → ∀ i : Fin 5,
      ∃ (u : X → Circle₂ → ℂ) (D : X → ℝ → ℂ),
        Continuous (fun w : X × Circle₂ => u w.1 w.2) ∧
        Continuous (fun w : X × ℝ => D w.1 w.2) ∧
        (∀ᵐ x ∂μ, ∀ᵐ z ∂ν, v t i x z = u x z) ∧
        (∀ x z, HasDerivAt (fun y : ℝ => u x (y : Circle₂)) (D x z) z) ∧
        (∀ x, if i = 2 ∨ i = 3 then u x (0 : ℝ) = 0 ∧ u x (1 : ℝ) = 0
          else D x 0 = 0 ∧ D x 1 = 0) := by
  sorry

end Coelestis.ContinuumMechanics
