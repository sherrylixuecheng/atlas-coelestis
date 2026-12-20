import Coelestis.QuantumFieldTheory.WignerParentAssembly
namespace Coelestis.QuantumFieldTheory
set_option autoImplicit false
example (G X : Type) [Group G] [MulAction G X] (o : X) (boost : X → G)
    (h : ∀ x, boost x • o = x) (x : X) := wigner_parent_assembly o boost h x
end Coelestis.QuantumFieldTheory
