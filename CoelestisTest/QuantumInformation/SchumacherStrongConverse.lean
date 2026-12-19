import Coelestis.QuantumInformation.SchumacherStrongConverse

open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
namespace Coelestis.QuantumInformation

example {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (n : ℕ) :
    (∑ x : Fin n → ι, ∏ j, (p (x j)).toReal) = 1 := by
  simpa using schumacher_weight_sum p (n := n) Finset.univ

example : Real.exp ((-1 : ℝ) * 2) < 1 := by rw [Real.exp_lt_one_iff]; norm_num

end Coelestis.QuantumInformation
