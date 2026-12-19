import Coelestis.QuantumInformation.HolevoBornTrace

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

example (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    holevoOutcome (fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℂ)) A () = 0 := by
  rw [holevo_outcome_trace _ (fun _ => Matrix.PosSemidef.zero)]
  simp

end Coelestis.QuantumInformation
