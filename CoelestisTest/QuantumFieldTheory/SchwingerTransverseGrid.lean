import Coelestis.QuantumFieldTheory.SchwingerTransverseGrid

/-! QF-25 · A positive and negative momentum on the same grid scale. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example :
    schwingerGridPoint 1 (3 / 4) = 1 / 2 ∧
    schwingerGridPoint 1 (-3 / 4) = -1 := by
  norm_num [schwingerGridPoint]

end Coelestis.QuantumFieldTheory
