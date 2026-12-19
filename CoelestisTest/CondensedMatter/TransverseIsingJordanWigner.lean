import Coelestis.CondensedMatter.TransverseIsingJordanWigner

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter

open Coelestis.CondensedMatter Fermionic Matrix

example : majorana (Sum.inl (0 : Fin 1)) * majorana (Sum.inr (0 : Fin 1)) =
    Complex.I • pauliZ (0 : Fin 1) :=
  transverse_ising_field_majoranas 0

example : majorana (Sum.inr (0 : Fin 2)) * majorana (Sum.inl (1 : Fin 2)) =
    Complex.I • (pauliX (0 : Fin 2) * pauliX (1 : Fin 2)) :=
  transverse_ising_bond_majoranas 0 1 (by decide)

end CoelestisTest.CondensedMatter
