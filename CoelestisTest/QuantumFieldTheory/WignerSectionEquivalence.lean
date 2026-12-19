import Coelestis.QuantumFieldTheory.WignerSectionEquivalence

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example {G X : Type*} [Group G] [MulAction G X] (o : X) (s : X → G)
    (hs : ∀ x, s x • o = x) (g : G) (x : X) :
    wignerSectionChange o s s hs hs (g • x) * wignerOrbitCocycle o s hs g x =
      wignerOrbitCocycle o s hs g x * wignerSectionChange o s s hs hs x :=
  wigner_section_change_cocycle o s s hs hs g x

end Coelestis.QuantumFieldTheory
