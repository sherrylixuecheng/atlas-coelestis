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
