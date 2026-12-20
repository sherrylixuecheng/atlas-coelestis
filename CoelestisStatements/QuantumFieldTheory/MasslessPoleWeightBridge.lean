import CoelestisStatements.QuantumFieldTheory.MasslessPoleWeight

/-! QF-20 · Coercing a nonnegative recovered shell measure to the real axis.
Human route: Källén--Lehmann spectral decomposition; see Reed--Simon,
https://www.astrosen.unam.mx/~aceves/Metodos/ebooks/reed_simon2.pdf#page=80.
-/
open MeasureTheory Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

theorem massless_pole_weight_of_coerced_shell
    (ρ : Measure ℝ) (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hρ : ρ = Measure.map (fun s : ℝ≥0 => (s : ℝ)) μ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
      ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹ ∂μ) atTop
      (𝓝 (ρ.real {0})) := by
  sorry

end Coelestis.QuantumFieldTheory
