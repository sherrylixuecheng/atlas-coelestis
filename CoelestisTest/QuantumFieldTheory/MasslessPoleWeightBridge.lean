import Coelestis.QuantumFieldTheory.MasslessPoleWeightBridge

open MeasureTheory
open scoped NNReal
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- A shell measure with a massless atom of weight `2` and a massive atom at `s = 1`:
the coerced real shell measure has zero-shell residue `2`, and the Abel limit of the
nonnegative mass-square integrals recovers exactly this weight. -/
example :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
      ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹
        ∂((2 : ℝ≥0) • Measure.dirac (0 : ℝ≥0) + Measure.dirac 1)) Filter.atTop (nhds 2) := by
  have h := massless_pole_weight_of_coerced_shell _
    ((2 : ℝ≥0) • Measure.dirac (0 : ℝ≥0) + Measure.dirac 1) rfl
  have hval : (Measure.map (fun s : ℝ≥0 => (s : ℝ))
      ((2 : ℝ≥0) • Measure.dirac (0 : ℝ≥0) + Measure.dirac 1)).real ({0} : Set ℝ) = 2 := by
    rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul,
      Measure.map_dirac' (f := fun s : ℝ≥0 => (s : ℝ)) (by fun_prop),
      Measure.map_dirac' (f := fun s : ℝ≥0 => (s : ℝ)) (by fun_prop)]
    · simp [Measure.real, Measure.dirac_apply']
    · exact (by fun_prop : Measurable (fun s : ℝ≥0 => (s : ℝ))).aemeasurable
  rwa [hval] at h

end Coelestis.QuantumFieldTheory
