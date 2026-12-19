import Coelestis.QuantumInformation.HolevoSingularMeasurement

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

example (b : OrthonormalBasis (Fin 2 × Fin 1) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1)))
    (k : Fin 2) : holevoBlock b 0 k = 0 := by simp [holevoBlock, holevoBorn]

example (b : OrthonormalBasis (Fin 2 × Fin 1) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1)))
    (k : Fin 2) : holevoBlock b 1 k = 1 := by
  simp [holevoBlock, holevoBorn, b.inner_eq_one]

end Coelestis.QuantumInformation
