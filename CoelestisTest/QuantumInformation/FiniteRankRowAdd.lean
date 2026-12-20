import Coelestis.QuantumInformation.FiniteRankRowAdd

set_option autoImplicit false
namespace Coelestis.QuantumInformation

#check rowAdd_involutive
#check rowAdd_linearIndependent

example : rowAdd (𝕜 := ℚ) (V := ℚ × ℚ) 0 1 3
      (fun k : Fin 2 => if k = 0 then (1, 0) else (0, 1)) 1 = (3, 1) := by
  norm_num [rowAdd]

end Coelestis.QuantumInformation
