import Coelestis.QuantumInformation.PovmNaimarkIsometry

set_option autoImplicit false
open Matrix
open scoped MatrixOrder ComplexOrder
namespace Coelestis.QuantumInformation

example : povmCoordinateProjector (ι := Fin 1) true (false, 0) (false, 0) = 0 := by
  simp [povmCoordinateProjector]

example : (povmDilation (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)))ᴴ *
    povmDilation (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  apply povm_dilation_isometry
  · exact fun _ => Matrix.PosSemidef.one
  · simp

end Coelestis.QuantumInformation
