import Coelestis.QuantumFieldTheory.ScalarOccupationHilbert

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : scalarOccupationEmbed (Fin 2) (Finsupp.single 0 1) 0 = 1 := by
  simp [scalar_occupation_embed_coordinate]

end Coelestis.QuantumFieldTheory
