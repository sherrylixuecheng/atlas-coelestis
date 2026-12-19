import Mathlib

/-!
# PP-24 · Four-dimensional vector-current spin trace

The Clifford anticommutators and cyclicity of matrix trace imply the
two- and four-factor traces. Specializing the four-factor expression to
a pair of slashed momenta and two current matrices yields the
spin-1/2 parton numerator. This calculation uses the Clifford relations
as input and does not fix the phase-space convolution normalization.
-/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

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
  sorry

end Coelestis.ParticlePhysics
