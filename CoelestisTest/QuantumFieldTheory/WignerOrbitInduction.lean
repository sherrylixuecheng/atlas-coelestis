import Coelestis.QuantumFieldTheory.WignerOrbitInduction

/-! Known-answer checks for `WignerOrbitInduction`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example {G X : Type*} [Group G] [MulAction G X] (o : X) (b : X → G)
    (hb : ∀ x, b x • o = x) (x : X) :
    wignerOrbitCocycle o b hb (1 * 1) x = 1 := by
  simpa using wigner_orbit_cocycle_one o b hb x

end Coelestis.QuantumFieldTheory
