import Coelestis.QuantumFieldTheory.ScatteringProductSpin

section

open Coelestis.QuantumFieldTheory

example (A : Matrix Bool Bool ℂ) :
    A + (2 : ℂ) • (1 : Matrix Bool Bool ℂ) =
      A + ((fun _ _ : Unit => (2 : ℂ)) () () - (0 : Matrix Unit Unit ℂ) () ()) •
        (1 : Matrix Bool Bool ℂ) := by
  refine scattering_spin_scalar_shift A _ (fun _ _ : Unit => (2 : ℂ)) (0 : Matrix Unit Unit ℂ) () 1 one_ne_zero ?_
  intro i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply] <;> ring

example (A : Matrix Bool Bool ℂ) (c : ℂ) :
    (A + c • (1 : Matrix Bool Bool ℂ)) false true = A false true := by
  simp [Matrix.one_apply]

end

/-! # QF-21 · Spin flip transports a nontrivial diagonal charge -/

section

open Coelestis.QuantumFieldTheory
open scoped Kronecker

private def flipSpin : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def spinCharge : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private theorem flipSpin_sq : flipSpin * flipSpin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipSpin, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem flipSpin_anticommutes : flipSpin * spinCharge = (-spinCharge) * flipSpin := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipSpin, spinCharge, Matrix.mul_apply, Fin.sum_univ_two]

example : -spinCharge = flipSpin * spinCharge * flipSpin := by
  have h := scattering_product_spin_shift spinCharge (-spinCharge) flipSpin flipSpin
    (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 1 1 0 flipSpin_sq (one_mul 1)
    1 one_ne_zero (by
      simp only [one_smul, Matrix.kronecker_zero, add_zero,
        ← Matrix.mul_kronecker_mul, one_mul, mul_one, flipSpin_anticommutes])
  simpa using h

end
