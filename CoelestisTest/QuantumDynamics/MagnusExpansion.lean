import Coelestis.QuantumDynamics.MagnusExpansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for QD-17

The time-dependent generator tI on a two-dimensional space witnesses pairwise
commutation and tests the integrated generator against a closed-form value.
-/

namespace Coelestis.QuantumDynamics.MagnusExpansionTest

open scoped Matrix.Norms.Operator

private noncomputable def generator (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  t • (1 : Matrix (Fin 2) (Fin 2) ℂ)

example : ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
    Continuous A ∧ (∀ s t, Commute (A s) (A t)) ∧ A 1 = 1 := by
  refine ⟨generator, continuous_id.smul continuous_const, fun s t => ?_, by simp [generator]⟩
  exact ((Commute.refl (1 : Matrix (Fin 2) (Fin 2) ℂ)).smul_left s).smul_right t

example : magnusFirst generator 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [magnusFirst]
  change (∫ s in (0 : ℝ)..1, s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [intervalIntegral.integral_smul_const, integral_id]
  norm_num

end Coelestis.QuantumDynamics.MagnusExpansionTest
