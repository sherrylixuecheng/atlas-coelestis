import Coelestis.QuantumDynamics.MagnusLocalConvergence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Normed

open Coelestis.QuantumDynamics

/-- A scalar unit generator gives the known first coefficient `zt`. -/
example (t : ℝ) (z : ℂ) :
    magnusCouplingSeries (fun _ : ℝ => (1 : ℂ)) t 1 (fun _ => z) = z * (t : ℂ) := by
  rw [magnusCouplingSeries_first]
  simp [Algebra.smul_def]

open scoped Matrix.Norms.Operator

private def noncommutingGenerator (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; (s : ℂ), 0]

private theorem noncommutingGenerator_continuous : Continuous noncommutingGenerator := by
  unfold noncommutingGenerator
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem noncommutingGenerator_witness :
    ¬ Commute (noncommutingGenerator 0) (noncommutingGenerator 1) := by
  intro h
  have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h.eq
  norm_num [noncommutingGenerator, Matrix.mul_apply, Fin.sum_univ_succ] at hEntry

/-- A noncommuting family has a strictly positive coupling within the convergence
disk at positive observation time. -/
example : ∃ z : ℂ, 0 < ‖z‖ ∧
    ‖z‖ * magnusIntegratedNorm noncommutingGenerator 1 < Real.log 2 ∧
    (¬ Commute (noncommutingGenerator 0) (noncommutingGenerator 1)) ∧
    Summable (fun n => ‖magnusCouplingSeries noncommutingGenerator 1 n (fun _ => z)‖) := by
  let L := magnusIntegratedNorm noncommutingGenerator 1
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let r := Real.log 2 / (2 * (L + 1))
  have hr : 0 < r := div_pos hlog (by positivity)
  have hBound : r * L < Real.log 2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (L + 1))]
    nlinarith [mul_nonneg hlog.le hL]
  have hNorm : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  refine ⟨(r : ℂ), by rwa [hNorm], by simpa only [hNorm] using hBound,
    noncommutingGenerator_witness, ?_⟩
  exact summable_norm_magnusCouplingSeries _ noncommutingGenerator_continuous _ zero_le_one _
    (by simpa only [hNorm] using hBound)
