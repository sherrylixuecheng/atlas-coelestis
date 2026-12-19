import Coelestis.QuantumInformation.SchumacherAchievableRate

open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
namespace Coelestis.QuantumInformation

example : (0 : ℝ) < ∑ _x ∈ (Finset.univ : Finset Unit), (1 : ℝ) := by simp

example : (schumacherKeep (κ := Unit) (η := Unit))ᴴ * schumacherKeep +
    (∑ j : Unit, (schumacherDrop () j)ᴴ * schumacherDrop () j) = 1 :=
  (schumacher_kraus_complete (η := Unit) ()).1

end Coelestis.QuantumInformation
