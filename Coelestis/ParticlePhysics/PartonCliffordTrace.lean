import Mathlib

/-!
# PP-22 · Four-dimensional vector-current spin trace

The Clifford anticommutators and cyclicity of matrix trace imply the
two- and four-factor traces. Specializing the four-factor expression to
a pair of slashed momenta and two current matrices yields the
spin-1/2 parton numerator. This calculation uses the Clifford relations
as input and does not fix the phase-space convolution normalization.
-/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

private theorem parton_trace_pair (A B : Matrix (Fin 4) (Fin 4) ℂ) (g : ℂ)
    (h : A * B + B * A = g • 1) : Matrix.trace (A * B) = 2 * g := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_add, Matrix.trace_mul_comm B A, Matrix.trace_smul,
    Matrix.trace_one] at ht
  norm_num [smul_eq_mul] at ht
  linear_combination ht / 2

private theorem parton_trace_sandwich (L A B R : Matrix (Fin 4) (Fin 4) ℂ) (g : ℂ)
    (h : A * B + B * A = g • 1) :
    Matrix.trace (L * A * B * R) + Matrix.trace (L * B * A * R) =
      g * Matrix.trace (L * R) := by
  rw [← Matrix.trace_add, show L * A * B * R + L * B * A * R =
    L * (A * B + B * A) * R by noncomm_ring, h, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, Matrix.trace_smul, smul_eq_mul]

/-- The trace of four Clifford factors in the order `A B C D`.
The `g` values are metric contractions, with signature carried by the
input matrices and anticommutators. -/
theorem parton_clifford_trace_four (A B C D : Matrix (Fin 4) (Fin 4) ℂ)
    (gab gac gad gbc gbd gcd : ℂ)
    (hab : A * B + B * A = (2 * gab) • 1)
    (hac : A * C + C * A = (2 * gac) • 1)
    (had : A * D + D * A = (2 * gad) • 1)
    (hbc : B * C + C * B = (2 * gbc) • 1)
    (hbd : B * D + D * B = (2 * gbd) • 1)
    (hcd : C * D + D * C = (2 * gcd) • 1) :
    Matrix.trace (A * B * C * D) =
      4 * (gab * gcd - gac * gbd + gad * gbc) := by
  have h₁ := parton_trace_sandwich A B C D (2 * gbc) hbc
  rw [parton_trace_pair A D (2 * gad) had] at h₁
  have h₂ := parton_trace_sandwich (A * C) B D 1 (2 * gbd) hbd
  simp only [mul_one, parton_trace_pair A C (2 * gac) hac] at h₂
  have h₃ := parton_trace_sandwich 1 A B (C * D) (2 * gab) hab
  simp only [one_mul, ← mul_assoc, parton_trace_pair C D (2 * gcd) hcd] at h₃
  rw [show Matrix.trace (B * A * C * D) = Matrix.trace (A * C * D * B) by
    rw [mul_assoc B A C, mul_assoc B (A * C) D, Matrix.trace_mul_comm]] at h₃
  linear_combination (h₁ - h₂ + h₃) / 2

end Coelestis.ParticlePhysics
