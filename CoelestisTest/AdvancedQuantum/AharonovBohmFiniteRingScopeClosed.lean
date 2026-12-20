import Coelestis.AdvancedQuantum.AharonovBohmFiniteRingScopeClosed

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example (flux : ℝ) (k : ℤ) :
    Set.range (abRingEnergy (flux + k)) = Set.range (abRingEnergy flux) :=
  abRingEnergy_integer_shift_range flux k

example : abRingEnergy ((3 : ℝ) / 4 + 1) 2 = abRingEnergy ((3 : ℝ) / 4) 1 := by
  simp only [abRingEnergy]
  push_cast
  ring

example : (1 : ℂ) ∈ Set.range (abRingEnergy (1 / 2 : ℝ)) := by
  refine ⟨-1, ?_⟩
  norm_num [abRingEnergy]

end Coelestis.AdvancedQuantum
