import Coelestis.QuantumInformation.FiniteRankRowAddSequence

set_option autoImplicit false
namespace Coelestis.QuantumInformation

#check rowAddSequence_linearIndependent

example {rows : Fin 2 → ℚ × ℚ}
    (hrows : LinearIndependent ℚ rows) :
    LinearIndependent ℚ (applyRowAddSequence
      [ { source := 0, target := 1, coefficient := (3 : ℚ), distinct := by decide }
      , { source := 1, target := 0, coefficient := (-2 : ℚ), distinct := by decide } ] rows) := by
  exact rowAddSequence_linearIndependent _ hrows

end Coelestis.QuantumInformation
