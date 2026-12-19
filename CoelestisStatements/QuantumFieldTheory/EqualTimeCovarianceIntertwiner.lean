import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Recovering spatial covariance from the equal-time intertwiner (QF-08 supplement)

Two actions that transform the same intertwined field labels can differ only
by an operator in the equal-time commutant. If that commutant is scalar, the
transported invariant vacuum is a simultaneous spatial eigenvector in the
second representation. If its simultaneous eigenvectors are confined to its
invariant vacuum line, the relative scalar is one. The existing equal-time
moment obstruction then applies with spatial intertwining derived from field
intertwining. The commutant and point-spectrum hypotheses are supplied for
bounded fields. Relativistic continuation and the freeness theorem remain open.
-/

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- A field intertwiner gives exact spatial intertwining when the target
equal-time commutant is scalar and the target only has the vacuum eigenline. -/
theorem equalTime_spatial_intertwining_of_field_intertwining {H K S I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (action : S → I → I)
    (V₁ : S → H ≃ₗᵢ[ℂ] H) (V₂ : S → K ≃ₗᵢ[ℂ] K)
    (F₁ : I → H →L[ℂ] H) (F₂ : I → K →L[ℂ] K)
    (Ω₁ : H) (Ω₂ : K) (hΩ₁ : Ω₁ ≠ 0)
    (hFixed₁ : ∀ s, V₁ s Ω₁ = Ω₁) (hFixed₂ : ∀ s, V₂ s Ω₂ = Ω₂)
    (hField : ∀ i x, U (F₁ i x) = F₂ i (U x))
    (hCov₁ : ∀ s i x, V₁ s (F₁ i x) = F₁ (action s i) (V₁ s x))
    (hCov₂ : ∀ s i y, V₂ s (F₂ i y) = F₂ (action s i) (V₂ s y))
    (hComm : ∀ C : K ≃ₗᵢ[ℂ] K, (∀ i y, C (F₂ i y) = F₂ i (C y)) →
      ∃ z : ℂ, ∀ y, C y = z • y)
    (hEigen : ∀ y : K, (∀ s, ∃ z : ℂ, V₂ s y = z • y) →
      ∃ z : ℂ, y = z • Ω₂) :
    ∀ s x, U (V₁ s x) = V₂ s (U x) := by
  sorry

end Coelestis.QuantumFieldTheory
