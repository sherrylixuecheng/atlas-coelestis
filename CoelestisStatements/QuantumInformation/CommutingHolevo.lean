import CoelestisStatements.QuantumInformation.DiagonalRelativeEntropyBoundary
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Holevo bound for a commuting ensemble (QI-09)

Simultaneously diagonal states are finite probability vectors. The diagonal
entries of each POVM effect define a stochastic readout of the basis index.
Applying weighted Jensen to x log x for each outcome proves data processing
for the relative entropy of every state against the strictly positive mean.
Averaging gives the Holevo bound in its relative-entropy form.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumInformation

/-- Stochastic measurement does not increase the mean relative entropy of diagonal states. -/
theorem commuting_holevo_bound {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (prior : α → ℝ) (p : α → ι → ℝ) (readout : ι → κ → ℝ)
    (hPrior : ∀ a, 0 ≤ prior a) (hp : ∀ a i, 0 ≤ p a i)
    (hReadout : ∀ i j, 0 ≤ readout i j)
    (hRow : ∀ i, ∑ j, readout i j = 1)
    (hMean : ∀ i, 0 < ∑ a, prior a * p a i) :
    let q := fun i => ∑ a, prior a * p a i
    let output := fun (w : ι → ℝ) j => ∑ i, readout i j * w i
    (∑ a, prior a * ∑ j, diagonalRelativeTerm (output (p a) j) (output q j)) ≤
      ∑ a, prior a * ∑ i, diagonalRelativeTerm (p a i) (q i) := by
  sorry

end Coelestis.QuantumInformation
