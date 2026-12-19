import Coelestis.QuantumFieldTheory.WeinbergWittenPeriodicCharge

/-! Finite periodic charge witness for QF-22. -/

open MeasureTheory
open scoped ComplexConjugate
namespace Coelestis.QuantumFieldTheory

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

example :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier 0 x * conj (AddCircle.fourier 0 x)
      ∂AddCircle.haarAddCircle) = 1 := by
  simpa using periodic_charge_phase_integral (T := 1) 0 0

example :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier 1 x * conj (AddCircle.fourier 0 x)
      ∂AddCircle.haarAddCircle) = 0 := by
  simpa using periodic_charge_phase_integral (T := 1) 0 1

end Coelestis.QuantumFieldTheory
