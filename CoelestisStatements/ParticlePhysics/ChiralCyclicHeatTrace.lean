import Mathlib

/-!
# PP-10 · Cancellation in a cyclic chiral heat regulator

A grading anticommutes with the Dirac insertion. For a bounded insertion
and a continuous cyclic trace, every positive even moment cancels
by cycling one Dirac factor past the grading. Summing the heat series
gives exact regulator independence of the global chiral trace. This
isolates the distinction between an ordinary cyclic trace and a local
chiral heat density for an unbounded Dirac operator.
-/

set_option autoImplicit false
open NormedSpace
open scoped Nat Matrix.Norms.Operator

namespace Coelestis.ParticlePhysics

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A bounded odd Dirac insertion leaves the global cyclic chiral heat trace
equal to the trace of the grading at all regulator times. -/
theorem chiral_cyclic_heat_trace_constant (Tr : A →L[ℝ] ℝ)
    (hCyclic : ∀ x y : A, Tr (x * y) = Tr (y * x)) (Γ D : A)
    (hGrade : Γ * D = -(D * Γ)) (t : ℝ) :
    Tr (Γ * exp ((-t) • (D ^ 2))) = Tr Γ := by
  sorry

/-- The equality for the ordinary trace of a finite complex chiral Dirac matrix. -/
theorem chiral_matrix_heat_trace_constant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ D : Matrix ι ι ℂ) (hGrade : Γ * D = -(D * Γ)) (t : ℝ) :
    Matrix.trace (Γ * exp ((-t) • (D ^ 2))) = Matrix.trace Γ := by
  sorry

end Coelestis.ParticlePhysics
