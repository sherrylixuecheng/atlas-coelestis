import Coelestis.QuantumInformation.SchumacherKrausConverse

open Set Filter Topology
open Matrix
open scoped Matrix
namespace Coelestis.QuantumInformation

example : ∑ a : Unit, ∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) j 0‖ ^ 2 = 1 :=
  schumacher_column_mass (fun _ : Unit => 1) (by simp) 0

example : (∑ _i : Fin 2, if (1/2 : ℝ) < 1/2 then (1/2 : ℝ) else 0) + (1/2 : ℝ) * 1 = 1/2 := by
  norm_num

end Coelestis.QuantumInformation
