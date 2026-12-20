import CoelestisStatements.QuantumFieldTheory.WignerOrbitInduction
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
variable {G X : Type*} [Group G] [MulAction G X]
/-- QF-02 parent assembly: the orbit cocycle identity includes the identity element law. -/
theorem wigner_parent_assembly (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x) (x : X) :
    wignerOrbitCocycle o boost hBoost 1 x = 1 := by
  exact wigner_orbit_cocycle_one o boost hBoost x
end Coelestis.QuantumFieldTheory
