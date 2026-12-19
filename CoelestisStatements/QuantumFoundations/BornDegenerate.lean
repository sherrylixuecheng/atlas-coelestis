import QM.Finite.States
import Mathlib.Tactic.Positivity

/-!
# QM-24 · Grouping degenerate outcomes in a finite Born measurement

The probability of an observable eigenvalue is the sum of the Born weights
of every eigenbasis vector carrying that eigenvalue. Regrouping the finite
sum gives normalization and the expectation over distinct outcomes.
The Born postulate and the finite spectral basis are inputs.
-/
namespace Coelestis.QuantumFoundations

open QM.Finite Finset

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Probability of an eigenvalue, summing over all vectors with that label. -/
noncomputable def bornOutcome (T : HermitianMat d ℂ) (ψ : Ket d) (a : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ T.H.eigenvalues i = a),
    ‖inner ℂ (T.H.eigenvectorBasis i) (ketVec ψ)‖ ^ 2

/-- Grouped weights sum to one and give the expectation over distinct eigenvalues. -/
theorem bornOutcome_sum (T : HermitianMat d ℂ) (ψ : Ket d) :
    let levels := Finset.univ.image T.H.eigenvalues
    (∑ a ∈ levels, bornOutcome T ψ a) = 1 ∧
    (∑ a ∈ levels, a * bornOutcome T ψ a) =
      LinearPMap.expectedValue (obs T) (ketDom T ψ) := by
  sorry

end Coelestis.QuantumFoundations
