import Coelestis.QuantumInformation.HolevoFinitePOVM

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

open scoped MatrixOrder
example : (∑ k : Fin 2, (if k = 0 then 1 else 0 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by simp

example : let M := fun k : Fin 2 => (if k = 0 then 1 else 0 : Matrix (Fin 2) (Fin 2) ℂ)
    (holevoLift M).adjoint ∘L holevoLift M = 1 := by
  intro M
  apply holevo_lift_isometry
  · intro k
    unfold M
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · simp [M]

end Coelestis.QuantumInformation
