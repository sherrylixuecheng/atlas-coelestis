import Coelestis.QuantumFieldTheory.GoldstoneSpectralAtom

/-! Known-answer checks for `GoldstoneSpectralAtom`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Set
open scoped NNReal

example :
    0 < (Measure.dirac (0 : ℝ≥0)) {0} ∧ (3 : ℂ) ≠ 0 := by
  classical
  apply goldstone_massless_atom_of_nonzero_pairing (Measure.dirac 0) (fun _ => 3)
  · exact integrable_dirac (by simp)
  · intro A hA
    by_cases ha : (0 : ℝ≥0) ∈ A
    · rw [MeasureTheory.restrict_dirac' hA, if_pos ha]
      simp
    · rw [MeasureTheory.restrict_dirac' hA, if_neg ha]
      simp
  · simp

end Coelestis.QuantumFieldTheory
