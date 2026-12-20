import Coelestis.QuantumFieldTheory.MasslessPoleWeight

/-!
# QF-20 · Massless residue of a recovered nonnegative shell measure

The shell recovery theorem uses a real mass coordinate, while the residue
formula uses a nonnegative mass-square measure. Under an explicit coercion
from `ℝ≥0`, the two zero-shell atoms agree, so the residue formula applies to
the recovered shell measure without adding assumptions to shell recovery.
Human route: the Källén--Lehmann spectral measure and its massless atom are
described in Reed--Simon, vol. II, p. 80,
https://www.astrosen.unam.mx/~aceves/Metodos/ebooks/reed_simon2.pdf#page=80.
-/

open MeasureTheory Filter
open scoped Topology NNReal
set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- A recovered real shell measure obtained by coercing a finite nonnegative
mass-square measure has the same zero-shell residue. -/
theorem massless_pole_weight_of_coerced_shell
    (ρ : Measure ℝ) (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hρ : ρ = Measure.map (fun s : ℝ≥0 => (s : ℝ)) μ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
      ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹ ∂μ) atTop
      (𝓝 (ρ.real {0})) := by
  rw [hρ]
  simp only [Measure.real]
  rw [Measure.map_apply (by fun_prop : Measurable (fun s : ℝ≥0 => (s : ℝ)))
    (measurableSet_singleton _)]
  have hpre : (fun s : ℝ≥0 => (s : ℝ)) ⁻¹' ({0} : Set ℝ) = ({0} : Set ℝ≥0) := by
    ext s
    simp
  rw [hpre]
  simpa [Measure.real] using (massless_pole_weight μ)

end Coelestis.QuantumFieldTheory
