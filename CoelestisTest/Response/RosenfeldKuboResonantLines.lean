import Coelestis.Response.RosenfeldKuboResonantLines

/-! # RS-14 · One signed microscopic resonance

The gap-two transition has product i. A real detector supported in [1,3]
samples the positive-frequency atomic line, giving integrated weight −π.
-/

set_option autoImplicit false

open Matrix Filter MeasureTheory Coelestis.Response
open scoped Topology

namespace CoelestisTest.Response

private def e (i : Fin 2) : ℝ := if i = 0 then 0 else 2
private def electric : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def magnetic : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def μ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![electric, 0, 0]
private def m : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![magnetic, 0, 0]
private noncomputable def φ (ω : ℝ) : ℝ := max 0 (1 - (ω - 2) ^ 2)

private theorem electricHermitian (a : Fin 3) : (μ a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [μ, electric, Matrix.conjTranspose_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

private theorem magneticHermitian (a : Fin 3) : (m a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [m, magnetic, Matrix.conjTranspose_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

private theorem transition : (∑ a, μ a 0 1 * m a 1 0) = Complex.I := by
  simp [μ, m, electric, magnetic, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

example :
    Tendsto (fun η => ∫ ω, φ ω * (rosenfeldDampedTrace e μ m 0 η ω).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  have hImag (n : Fin 2) (hn : n ≠ 0) : (∑ a, μ a 0 n * m a n 0).re = 0 := by
    fin_cases n
    · exact (hn rfl).elim
    · simp [transition]
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hBound (ω : ℝ) : |φ ω| ≤ 1 := by
    unfold φ
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by nlinarith [sq_nonneg (ω - 2)])
  have h := (rosenfeld_switched_real_trace_resonant_lines e μ m 0
    electricHermitian magneticHermitian hImag φ hφ 1 hBound).2.2
  have hErase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hStrength : rotatoryStrength μ m 0 1 = 1 := by
    rw [rotatoryStrength, transition, Complex.I_im]
  have hPositive : φ (e 1 - e 0) = 1 := by norm_num [e, φ]
  have hNegative : φ (-(e 1 - e 0)) = 0 := by norm_num [e, φ]
  simpa only [hErase, Finset.sum_singleton, hStrength, hPositive, hNegative, add_zero,
    mul_one] using h

end CoelestisTest.Response
