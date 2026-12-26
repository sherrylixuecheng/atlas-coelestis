import Coelestis.QuantumInformation.SpectralEntropyConcavity

/-!
Known values: the identity projection on one level has zero entropy, and concavity applies to an
equal mixture of two singular matrices.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Matrix
open scoped ComplexOrder

/-- The one-level pure state. -/
example : spectralVonNeumannEntropy (Matrix.isHermitian_one (n := Fin 1) (α := ℂ)) = 0 :=
  spectralVonNeumannEntropy_eq_zero_of_idempotent _ (mul_one 1)

/-- The hypotheses of concavity hold for a mixture of singular (zero) matrices. -/
example (h : (∑ _k : Fin 2, ((2⁻¹ : ℝ) : ℂ) •
    (0 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian) :
    ∑ _k : Fin 2, (2⁻¹ : ℝ) * spectralVonNeumannEntropy
      (PosSemidef.zero (n := Fin 2) (R := ℂ)).isHermitian ≤ spectralVonNeumannEntropy h :=
  spectralVonNeumannEntropy_concave (p := fun _ => 2⁻¹) (ρ := fun _ => 0)
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])
    (fun _ => PosSemidef.zero) h

end Coelestis.QuantumInformation.Test
