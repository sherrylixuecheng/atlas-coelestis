import Coelestis.QuantumFieldTheory.PlateMaxwellSeparation

/-!
# Tests for `PlateMaxwellSeparation`

Non-vacuity: at `q = 0`, `ω = 1`, a vanishing electric field and the constant magnetic
profile `H = (0, 1, 0)` satisfy the Ampère relation at the wall, so
`plate_maxwell_conductor_boundary` applies and turns the perfect-conductor condition into
Neumann data for `H_y`. The zero fields satisfy both Maxwell relations, so
`plate_maxwell_scalar_equations` applies as well. Known answer: the Fourier curl of the
constant field `(0, 1, 0)` at momentum `1` is `(0, 0, i)`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex

/-- Known answer: `curl (0, 1, 0) = (0, 0, i q)` at `q = 1`. -/
example : plateFourierCurl 1 (fun _ => ![0, 1, 0]) 0 = ![0, 0, I] := by
  ext i
  fin_cases i <;> simp [plateFourierCurl]

/-- The constant magnetic profile satisfies Ampère's relation with vanishing `E`. -/
private theorem constant_H_ampere :
    plateFourierCurl 0 (fun _ => ![0, 1, 0]) 0 = (-I * ((1 : ℝ) : ℂ)) • (fun _ : ℝ => (0 : Fin 3 → ℂ)) 0 := by
  ext i
  fin_cases i <;> simp [plateFourierCurl]

/-- Non-vacuity of the boundary theorem: the conductor condition gives Neumann data. -/
example : deriv (fun x : ℝ => (fun _ : ℝ => (![0, 1, 0] : Fin 3 → ℂ)) x 1) 0 = 0 :=
  ((plate_maxwell_conductor_boundary 0 1 (fun _ => 0) (fun _ => ![0, 1, 0]) 0 one_ne_zero
    constant_H_ampere).1 ⟨by simp, by simp⟩).2

/-- Non-vacuity of the scalar reduction: the vacuum solves both Maxwell relations. -/
example (z : ℝ) :
    deriv (deriv (fun x => (fun _ : ℝ => (0 : Fin 3 → ℂ)) x 1)) z =
      (((2 : ℝ) : ℂ) ^ 2 - ((1 : ℝ) : ℂ) ^ 2) * (fun _ : ℝ => (0 : Fin 3 → ℂ)) z 1 :=
  (plate_maxwell_scalar_equations 2 1 (fun _ => 0) (fun _ => 0)
    (fun _ => by ext i; fin_cases i <;> simp [plateFourierCurl])
    (fun _ => by ext i; fin_cases i <;> simp [plateFourierCurl]) z).1

end Coelestis.QuantumFieldTheory
