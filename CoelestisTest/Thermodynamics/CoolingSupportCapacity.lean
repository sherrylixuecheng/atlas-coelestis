import Coelestis.Thermodynamics.CoolingSupportCapacity

open Set Filter Topology
namespace Coelestis.Thermodynamics

example : (1 : ℝ) - 0 ≤ ∑ _i : Unit, ∑ _j : Unit, (1 : ℝ) := by
  simpa using cooling_ground_capacity (Finset.univ : Finset Unit) (∅ : Finset Unit)
    (fun _ _ => 1) (by simp) (by simp)

example : (1 / 4 : ℝ) * (3 - 2) = 1 / 4 := by norm_num

end Coelestis.Thermodynamics
