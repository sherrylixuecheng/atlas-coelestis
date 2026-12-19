import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# QA-34 · Repeatability of the mixed-state Lüders update

For a finite density matrix ρ and an orthogonal projector P, the outcome
probability is tr(Pρ) and the conditioned matrix is PρP/tr(Pρ). The
proof works algebraically for idempotent P and nonzero normalization.
Trace cyclicity makes the posterior trace one. Its support is inside P, so
a second measurement produces probability one and leaves the posterior
fixed. This extends pure-vector repeatability to mixed density matrices.
-/

namespace Coelestis.AdvancedQuantum

open Matrix

/-- Trace-normalized compressed matrix. -/
noncomputable def projectiveDensityPosterior {n : Type*} [Fintype n]
    (P ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (trace (P * ρ))⁻¹ • (P * ρ * P)

/-- The normalized mixed-state outcome recurs with certainty and is left fixed. -/
theorem mixed_projective_repeatability {n : Type*} [Fintype n]
    (P ρ : Matrix n n ℂ) (hP : P * P = P) (hOutcome : trace (P * ρ) ≠ 0) :
    trace (P * projectiveDensityPosterior P ρ) = 1 ∧
      projectiveDensityPosterior P (projectiveDensityPosterior P ρ) =
        projectiveDensityPosterior P ρ := by
  have htr : trace ((P * ρ) * P) = trace (P * ρ) := by
    rw [trace_mul_comm (P * ρ) P, ← mul_assoc, hP]
  have hLeft : P * projectiveDensityPosterior P ρ = projectiveDensityPosterior P ρ := by
    unfold projectiveDensityPosterior
    rw [Matrix.mul_smul, ← mul_assoc P (P * ρ) P, ← mul_assoc P P ρ, hP]
  have hRight : projectiveDensityPosterior P ρ * P = projectiveDensityPosterior P ρ := by
    unfold projectiveDensityPosterior
    rw [Matrix.smul_mul, mul_assoc (P * ρ) P P, hP]
  have hRepeat : trace (P * projectiveDensityPosterior P ρ) = 1 := by
    rw [hLeft, projectiveDensityPosterior, trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ hOutcome]
  exact ⟨hRepeat, by
    conv_lhs => rw [projectiveDensityPosterior, hRepeat, hLeft, hRight, inv_one, one_smul]⟩

end Coelestis.AdvancedQuantum
