import Coelestis.QuantumInformation.SchumacherKrausConverse

open Set Filter Topology
open Matrix
open scoped Matrix
namespace Coelestis.QuantumInformation

example : ∑ a : Unit, ∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) j 0‖ ^ 2 = 1 :=
  schumacher_column_mass (fun _ : Unit => 1) (by simp) 0

/-- Two scalar Kraus operators with amplitudes `3/5`, `4/5`: column mass `9/25 + 16/25 = 1`. -/
example : ∑ a : Fin 2, ∑ j : Fin 2,
    ‖(![(3 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), (4 / 5 : ℂ) • 1] a) j 1‖ ^ 2 = 1 :=
  schumacher_column_mass _ (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← add_smul]
    rw [show (3 / 5 : ℂ) * star (3 / 5 : ℂ) + 4 / 5 * star (4 / 5 : ℂ) = 1 by
      simp [map_div₀, map_ofNat]; norm_num, one_smul]) 1

/-- Compressing a qubit source `p = (1/4, 3/4)` into a one-dimensional register: with the
threshold `u = 4/5` no eigenvalue exceeds `u`, so every code has fidelity at most `4/5`. -/
example :
    (∑ a : Fin 2, ∑ b : Unit,
      ‖∑ i : Fin 2, ((![1 / 4, 3 / 4] i : ℝ) : ℂ) *
        ((Matrix.of fun (i : Fin 2) (_ : Fin 1) => if i = 0 then (1 : ℂ) else 0) *
          (Matrix.of fun (_ : Fin 1) (i : Fin 2) => if i = a then (1 : ℂ) else 0)) i i‖ ^ 2) ≤
      4 / 5 := by
  have h := schumacher_arbitrary_code_converse
    (fun a : Fin 2 => Matrix.of fun (_ : Fin 1) (i : Fin 2) => if i = a then (1 : ℂ) else 0)
    (fun _ : Unit => Matrix.of fun (i : Fin 2) (_ : Fin 1) => if i = 0 then (1 : ℂ) else 0)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    ![1 / 4, 3 / 4] (fun i => by fin_cases i <;> simp <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (4 / 5) (by norm_num)
  refine h.trans (le_of_eq ?_)
  simp [Fin.sum_univ_two]
  norm_num

end Coelestis.QuantumInformation
