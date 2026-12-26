import CoelestisStatements.QuantumInformation.SpectralVonNeumannEntropy

import Mathlib.Analysis.Convex.Jensen

/-!
# QI-01 · Concavity of the von Neumann entropy without faithfulness

Finite-dimensional complex matrices and the entropy `spectralVonNeumannEntropy`. For a positive
semidefinite `A` and a unitary `U`, the diagonal of `U* A U` is a doubly stochastic image of the
spectrum, so Jensen's inequality bounds the entropy of `A` by the entropy of that diagonal.
Evaluating a mixture in its own eigenbasis and applying Jensen once more gives concavity. The
matrices may be singular and need not commute; unit trace is not used.

Bridges to the Physlib and AxQMLib entropies are outside this file.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

open scoped ComplexOrder

variable {d : ℕ}

/-- The entropy is at most the entropy of the diagonal in any orthonormal basis. -/
theorem spectralVonNeumannEntropy_le_diagonal {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hPSD : A.PosSemidef) (hU : U * star U = 1) (hU' : star U * U = 1) :
    spectralVonNeumannEntropy hA ≤ ∑ i, Real.negMulLog ((star U * A * U) i i).re := by
  sorry

/-- **Concavity** of the von Neumann entropy for finite mixtures of positive semidefinite matrices,
with no rank or commutation hypothesis. -/
theorem spectralVonNeumannEntropy_concave {κ : Type*} [Fintype κ] {p : κ → ℝ}
    {ρ : κ → Matrix (Fin d) (Fin d) ℂ} (hWeight : ∀ k, 0 ≤ p k) (hSum : ∑ k, p k = 1)
    (hPSD : ∀ k, (ρ k).PosSemidef) (hMix : (∑ k, (p k : ℂ) • ρ k).IsHermitian) :
    ∑ k, p k * spectralVonNeumannEntropy (hPSD k).isHermitian ≤
      spectralVonNeumannEntropy hMix := by
  sorry

/-- A Hermitian idempotent (in particular a pure state) has zero entropy. -/
theorem spectralVonNeumannEntropy_eq_zero_of_idempotent {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hIdem : ρ * ρ = ρ) : spectralVonNeumannEntropy hρ = 0 := by
  sorry

/-- Positivity cannot be dropped: with `Real.negMulLog` extended to negative arguments, the
midpoint inequality between `-1` and `0` fails. -/
theorem negMulLog_not_concave_on_negatives :
    Real.negMulLog (2⁻¹ * (-1) + 2⁻¹ * 0) <
      2⁻¹ * Real.negMulLog (-1) + 2⁻¹ * Real.negMulLog 0 := by
  sorry

end Coelestis.QuantumInformation
