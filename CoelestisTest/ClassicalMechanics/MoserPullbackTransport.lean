import Coelestis.ClassicalMechanics.MoserPullbackTransport

set_option autoImplicit false

open Coelestis.ClassicalMechanics

open scoped Matrix Matrix.Norms.Operator

example (F : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * F * 1 = 1ᵀ * F * 1 :=
  moser_pullback_transport (fun _ => 1) (fun _ => F) (fun _ => 0) (fun _ => 0)
    (fun s => by
      change HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 * 1) s
      rw [Matrix.zero_mul]
      exact hasDerivAt_const s _)
    (fun s => by
      change HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) (1ᵀ * 0ᵀ) s
      rw [Matrix.transpose_zero, Matrix.mul_zero]
      exact hasDerivAt_const s _)
    (fun _ => hasDerivAt_const _ F) (fun _ => by simp) t

/-- CM-53: a flow with nonzero velocity gradient `A = 1` (uniform expansion). The Jacobian is
`J t = eᵗ · 1`, the transported form is `Ω t = e^{-2t} F`, and the Moser equation
`Ω' + AᵀΩ + ΩA = -2Ω + Ω + Ω = 0` holds. The pullback `JᵀΩJ` stays equal to `F`. -/
example (F : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (Real.exp t • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * (Real.exp (-2 * t) • F) *
      (Real.exp t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = F := by
  have h := moser_pullback_transport (fun s => Real.exp s • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun s => Real.exp (-2 * s) • F) (fun _ => 1) (fun s => (Real.exp (-2 * s) * (-2 * 1)) • F)
    (fun s => by
      simp only [Matrix.one_mul]
      exact (Real.hasDerivAt_exp s).smul_const _)
    (fun s => by
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one]
      exact (Real.hasDerivAt_exp s).smul_const _)
    (fun s => ((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.smul_const F)
    (fun s => by
      simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, ← add_smul]
      rw [show Real.exp (-2 * s) * (-2 * 1) + Real.exp (-2 * s) + Real.exp (-2 * s) = 0 by ring,
        zero_smul])
    t
  rw [h]
  simp
