import CoelestisStatements.QuantumInformation.HolevoFinitePOVM

/-!
# QI-09 · The dilated block probabilities are the original Born rule

Cyclicity of the rectangular trace moves the isometry to the output
space. Each coordinate projector then retains precisely one outcome.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Identification for any input, without invertibility of an effect. -/
theorem holevo_outcome_trace (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (k : κ) :
    holevoOutcome M A k =
      (LinearMap.trace ℂ _ (A.toLinearMap ∘ₗ (M k).toEuclideanLin)).re := by
  sorry

/-- Positive input of trace one gives a probability law, including when
some of the effects vanish. -/
theorem holevo_outcome_law (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (ht : ∑ k, M k = 1) (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (ha : A.IsPositive) (htr : LinearMap.trace ℂ _ A.toLinearMap = 1) :
    (∀ k, 0 ≤ holevoOutcome M A k) ∧ ∑ k, holevoOutcome M A k = 1 := by
  sorry

/-- The distribution used as the reference by the information bound
is exactly the marginal obtained by averaging over the source label. -/
theorem holevo_outcome_mean {α : Type*} [Fintype α]
    (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (p : α → ℝ) (ρ : α → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (k : κ) :
    holevoOutcome M (∑ a, p a • ρ a) k = ∑ a, p a * holevoOutcome M (ρ a) k := by
  sorry

end Coelestis.QuantumInformation
