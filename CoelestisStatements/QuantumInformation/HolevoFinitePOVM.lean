import CoelestisStatements.QuantumInformation.HolevoSingularMeasurement
import CoelestisStatements.QuantumInformation.PovmNaimarkIsometry

/-!
# QI-09 · Finite POVM Holevo bound in the Naimark representation

For every finite family of positive effects summing to one use the
square-root dilation of QI-120. The recorded probabilities are block
sums in its coordinate basis. Compression of those blocks is exactly
the original effect by povm_dilation_compression. The mean contains
each positively weighted signal in its support. Zero priors and singular
signals are allowed. Information is expressed in nats.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def holevoLift (M : κ → Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (κ × ι) :=
  (povmDilation M).toEuclideanLin.toContinuousLinearMap

/-- The matrix isometry remains an isometry in the entropy API. -/
theorem holevo_lift_isometry (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (ht : ∑ k, M k = 1) : (holevoLift M).adjoint ∘L holevoLift M = 1 := by
  sorry

noncomputable def holevoOutcome (M : κ → Matrix ι ι ℂ)
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : κ → ℝ :=
  holevoBlock (EuclideanSpace.basisFun (κ × ι) ℂ)
    (holevoLift M ∘L A ∘L (holevoLift M).adjoint)

/-- Relative entropy decreases for every finite POVM, even with a singular mean. -/
theorem holevo_povm_dpi [Nonempty ι] (M : κ → Matrix ι ι ℂ)
    (hm : ∀ k, (M k).PosSemidef) (ht : ∑ k, M k = 1)
    (A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (ha : A.IsPositive) (hb : B.IsPositive) (hs : A.HasSupportLE B) :
    (∑ k, holevoOutcome M A k * (Real.log (holevoOutcome M A k) -
      Real.log (holevoOutcome M B k))) ≤ quantumRelativeEntropy A B := by
  sorry

/-- Weighted information bound. Normalized priors and unit-trace states
are included explicitly in the ensemble formulation. -/
theorem holevo_finite_povm [Nonempty ι] [Fintype α] (M : κ → Matrix ι ι ℂ)
    (hm : ∀ k, (M k).PosSemidef) (ht : ∑ k, M k = 1)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (_hp1 : ∑ a, p a = 1)
    (ρ : α → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hr : ∀ a, (ρ a).IsPositive)
    (_htr : ∀ a, LinearMap.trace ℂ _ (ρ a).toLinearMap = 1) :
    let σ := ∑ a, p a • ρ a
    (∑ a, p a * ∑ k, holevoOutcome M (ρ a) k *
      (Real.log (holevoOutcome M (ρ a) k) - Real.log (holevoOutcome M σ k))) ≤
      ∑ a, p a * quantumRelativeEntropy (ρ a) σ := by
  sorry

end Coelestis.QuantumInformation
