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

/-- An unsharp two-outcome qubit POVM `M₀ = diag(1/3, 2/3)`, `M₁ = diag(2/3, 1/3)`. -/
private theorem unsharp_psd (k : Fin 2) :
    (if k = 0 then Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]
      else Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]).PosSemidef := by
  split
  · exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> simp [Complex.le_def] <;> norm_num)
  · exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> simp [Complex.le_def] <;> norm_num)

/-- The Naimark dilation of the unsharp POVM is an isometry. -/
example : (povmDilation (fun k : Fin 2 => if k = 0 then Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]
      else Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]))ᴴ *
    povmDilation (fun k : Fin 2 => if k = 0 then Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]
      else Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]) = 1 := by
  apply povm_dilation_isometry _ unsharp_psd
  simp only [Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    Matrix.diagonal_add]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Known answer: compressing the outcome-`0` projector returns the effect `diag(1/3, 2/3)`. -/
example : (povmDilation (fun k : Fin 2 => if k = 0 then Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]
      else Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]))ᴴ * povmCoordinateProjector (ι := Fin 2) (0 : Fin 2) *
    povmDilation (fun k : Fin 2 => if k = 0 then Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]
      else Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]) = Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3] := by
  rw [povm_dilation_compression _ unsharp_psd]
  simp

end Coelestis.QuantumInformation
