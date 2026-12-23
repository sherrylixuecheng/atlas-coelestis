import Coelestis.Electromagnetism.HelmholtzFundamentalSolution

/-!
# Tests for EL-10 infrastructure: Helmholtz fundamental solution

Non-vacuity: a smooth bump function is a `C²` compactly supported test function, and the
fundamental-solution identity then evaluates its pairing to `-1`. Known answers for the
definitions: the Green function at a unit vector with `k = 0` is `1/(4π)`, its value at the
origin is `0` by convention, and the coordinate Laplacian of a constant is `0`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.Test

open MeasureTheory Real
open Coelestis.Electromagnetism

/-- Hypotheses can hold together: a smooth bump gives a nonzero `C²` compactly supported
test function. -/
private theorem testFunction_witness :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ φ 0 = 1 := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨fun x => ((f x : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (f.contDiff (n := 2))
  · exact f.hasCompactSupport.comp_left Complex.ofReal_zero
  · simp [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]

/-- The identity applied to the bump: its pairing with `G` is `-1`. -/
private theorem bump_pairing (k : ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      ∫ x, helmholtzGreen3 k x * (coordLaplacian3 φ x + (k : ℂ) ^ 2 * φ x) = -1 := by
  obtain ⟨φ, hS, hC, h0⟩ := testFunction_witness
  exact ⟨φ, hS, hC, by rw [helmholtzGreen3_fundamental_solution k φ hS hC, h0]⟩

/-- Known answer: `G` with `k = 0` at a unit vector is `1/(4π)`. -/
private theorem helmholtzGreen3_unit :
    helmholtzGreen3 0 (EuclideanSpace.single 0 (1 : ℝ)) = 1 / (4 * π) := by
  simp [helmholtzGreen3]

/-- Known answer: `G 0 = 0` by the division convention. -/
private theorem helmholtzGreen3_origin (k : ℝ) : helmholtzGreen3 k 0 = 0 := by
  simp [helmholtzGreen3]

/-- Known answer: the coordinate Laplacian of a constant vanishes. -/
private theorem coordLaplacian3_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    coordLaplacian3 (fun _ => c) x = 0 := by
  simp [coordLaplacian3]

end Coelestis.Electromagnetism.Test
