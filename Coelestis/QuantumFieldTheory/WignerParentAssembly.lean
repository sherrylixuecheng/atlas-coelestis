import Coelestis.QuantumFieldTheory.WignerOrbitInduction
namespace Coelestis.QuantumFieldTheory
variable {G X : Type*} [Group G] [MulAction G X]
set_option autoImplicit false
 theorem wigner_parent_assembly (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x) (x : X) :
    wignerOrbitCocycle o boost hBoost 1 x = 1 :=
  wigner_orbit_cocycle_one o boost hBoost x
end Coelestis.QuantumFieldTheory
