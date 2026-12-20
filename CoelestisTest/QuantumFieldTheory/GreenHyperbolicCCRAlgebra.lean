import CoelestisStatements.QuantumFieldTheory.GreenHyperbolicCCRAlgebra

namespace Coelestis.QuantumFieldTheory
example {V : Type*} [AddCommGroup V] (G : GreenHyperbolicKGQuotient V) (f g : V) :=
  causalCommutator_bisolution G f g
end Coelestis.QuantumFieldTheory
