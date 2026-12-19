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

private theorem chiral_trace_succ_power_zero (Tr : A →L[ℝ] ℝ)
    (hCyclic : ∀ x y : A, Tr (x * y) = Tr (y * x)) (Γ D : A)
    (hGrade : Γ * D = -(D * Γ)) (n : ℕ) :
    Tr (Γ * (D ^ 2) ^ (n + 1)) = 0 := by
  have hPower : Commute D ((D ^ 2) ^ n) := ((Commute.refl D).pow_right 2).pow_right n
  have hMove : Tr (Γ * (D ^ 2) ^ (n + 1)) =
      Tr ((Γ * D) * (D * (D ^ 2) ^ n)) := by
    rw [pow_succ' (D ^ 2) n, pow_two]
    simp only [mul_assoc]
  have hReturn : Tr ((D * Γ) * (D * (D ^ 2) ^ n)) =
      Tr (Γ * (D ^ 2) ^ (n + 1)) := by
    rw [mul_assoc D Γ _, hCyclic D, mul_assoc Γ, hPower.eq]
    congr 1
    rw [pow_succ (D ^ 2) n, pow_two]
    simp only [mul_assoc]
  rw [hGrade, neg_mul, map_neg, hReturn] at hMove
  linarith

/-- A bounded odd Dirac insertion leaves the global cyclic chiral heat trace
equal to the trace of the grading at all regulator times. -/
theorem chiral_cyclic_heat_trace_constant (Tr : A →L[ℝ] ℝ)
    (hCyclic : ∀ x y : A, Tr (x * y) = Tr (y * x)) (Γ D : A)
    (hGrade : Γ * D = -(D * Γ)) (t : ℝ) :
    Tr (Γ * exp ((-t) • (D ^ 2))) = Tr Γ := by
  let X : A := (-t) • (D ^ 2)
  let L : A →L[ℝ] ℝ := Tr.comp (ContinuousLinearMap.mul ℝ A Γ)
  have hTr (n : ℕ) : L (X ^ n) = if n = 0 then Tr Γ else 0 := by
    cases n with
    | zero => simp [L]
    | succ n =>
      change Tr (Γ * (((-t) • (D ^ 2)) ^ (n + 1))) = _
      rw [smul_pow, mul_smul_comm, map_smul,
        chiral_trace_succ_power_zero Tr hCyclic Γ D hGrade n, smul_zero,
        if_neg (Nat.succ_ne_zero n)]
  have hSum := (exp_series_hasSum_exp' (𝕂 := ℝ) X).map L L.continuous
  have hTerm (n : ℕ) : L ((n !⁻¹ : ℝ) • X ^ n) = if n = 0 then Tr Γ else 0 := by
    rw [map_smul, hTr]
    split_ifs with h
    · subst n
      simp
    · simp
  change HasSum (fun n : ℕ => L ((n !⁻¹ : ℝ) • X ^ n)) (L (exp X)) at hSum
  simp only [hTerm] at hSum
  have hZero : HasSum (fun n : ℕ => if n = 0 then Tr Γ else 0) (Tr Γ) :=
    hasSum_ite_eq 0 (Tr Γ)
  exact hSum.unique hZero

/-- The equality for the ordinary trace of a finite complex chiral Dirac matrix. -/
theorem chiral_matrix_heat_trace_constant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ D : Matrix ι ι ℂ) (hGrade : Γ * D = -(D * Γ)) (t : ℝ) :
    Matrix.trace (Γ * exp ((-t) • (D ^ 2))) = Matrix.trace Γ := by
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  apply Complex.ext
  · exact chiral_cyclic_heat_trace_constant (Complex.reCLM.comp L)
      (fun x y => congrArg Complex.re (Matrix.trace_mul_comm x y)) Γ D hGrade t
  · exact chiral_cyclic_heat_trace_constant (Complex.imCLM.comp L)
      (fun x y => congrArg Complex.im (Matrix.trace_mul_comm x y)) Γ D hGrade t

end Coelestis.ParticlePhysics
