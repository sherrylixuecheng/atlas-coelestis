import Hilbert6.Spectral.OperatorIntegral
import Hilbert6.Spectral.Unbounded.Integral
import Mathlib.Tactic

/-!
# QF-20 · Positive connected mass spectral measure from joint projections

Subtract the vacuum component of a field-created vector. The scalar measure
associated to the joint momentum projection-valued measure in that vector
is positive, and pushing it forward by the measurable nonnegative
mass-square symbol gives a mass measure. Its atoms are joint spectral
projections onto mass shells, and bounded Borel mass kernels reproduce the
corresponding connected matrix elements. The joint spectral measure for a
given field theory and Lorentz-invariant disintegration of the full
two-point distribution remain separate.
-/

set_option autoImplicit false

open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal

namespace Coelestis.QuantumFieldTheory

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal subtraction of the vacuum component for a unit vacuum. -/
noncomputable def connectedFieldVector (vacuum fieldVacuum : H) : H :=
  fieldVacuum - ⟪vacuum, fieldVacuum⟫_ℂ • vacuum

/-- The connected field excitation is orthogonal to the vacuum. -/
theorem connected_field_vector_orthogonal (vacuum fieldVacuum : H) (hVac : ‖vacuum‖ = 1) :
    ⟪vacuum, connectedFieldVector vacuum fieldVacuum⟫_ℂ = 0 := by
  simp [connectedFieldVector, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hVac]

/-- Mass-square pushforward of the positive scalar measure of the connected excitation. -/
noncomputable def connectedMassMeasure (P : ProjectionValuedMeasure X H)
    (massSq : X → ℝ≥0) (vacuum fieldVacuum : H) : Measure ℝ≥0 :=
  Measure.map massSq (P.assoc (connectedFieldVector vacuum fieldVacuum))

/-- A mass Borel set measures the connected state's projected weight in its inverse image. -/
theorem connected_mass_measure_borel (P : ProjectionValuedMeasure X H) (massSq : X → ℝ≥0)
    (hMass : Measurable massSq) (vacuum fieldVacuum : H) (E : Set ℝ≥0) (hE : MeasurableSet E) :
    ((connectedMassMeasure P massSq vacuum fieldVacuum) E).toReal =
      (⟪connectedFieldVector vacuum fieldVacuum,
        P (massSq ⁻¹' E) (connectedFieldVector vacuum fieldVacuum)⟫_ℂ).re := by
  rw [connectedMassMeasure, Measure.map_apply hMass hE, P.assoc_apply _ (hMass hE)]

/-- The connected spectral integral equals the projected matrix element for each
bounded measurable mass kernel. The nonnegative mass symbol includes continuous spectra. -/
theorem connected_mass_measure_integral (P : ProjectionValuedMeasure X H) (massSq : X → ℝ≥0)
    (hMass : Measurable massSq) (vacuum fieldVacuum : H)
    (f : ℝ≥0 → ℂ) (hf : f ∈ BddMeasurable ℝ≥0) :
    (∫ s, f s ∂connectedMassMeasure P massSq vacuum fieldVacuum) =
      ⟪connectedFieldVector vacuum fieldVacuum,
        P.integral (f ∘ massSq) (connectedFieldVector vacuum fieldVacuum)⟫_ℂ := by
  have hComp : f ∘ massSq ∈ BddMeasurable X :=
    ⟨hf.1.comp hMass, by
      obtain ⟨C, hC⟩ := hf.2
      exact ⟨C, fun x => hC (massSq x)⟩⟩
  rw [connectedMassMeasure, integral_map hMass.aemeasurable hf.1.aestronglyMeasurable,
    P.inner_integral hComp]
  <;> rfl

/-- A vanishing field-created vector produces the zero connected mass measure. -/
theorem connected_mass_measure_zero_of_zero_field
    (P : ProjectionValuedMeasure X H) (massSq : X → ℝ≥0)
    (vacuum : H) (hField : (0 : H) = 0) :
    connectedMassMeasure P massSq vacuum 0 = 0 := by
  rw [connectedMassMeasure, connectedFieldVector]
  have hz : (0 : H) - ⟪vacuum, (0 : H)⟫_ℂ • vacuum = 0 := by simp
  rw [hz, Hilbert6.Spectral.Unbounded.assoc_zero P, Measure.map_zero]

end Coelestis.QuantumFieldTheory
