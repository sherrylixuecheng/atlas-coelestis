import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Unitary uniqueness of cyclic vacuum reconstruction (QF-09 supplement)

Two complete realizations of the same cyclic vacuum Gram form carry a unique
linear isometry equivalence matching their vacuum orbit maps. A common action
on the orbit labels then gives intertwining on that orbit. This establishes
uniqueness at the reconstructed cyclic-domain level. Distributional
construction and verification of Wightman covariance and spectrum remain open.
-/

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Matching positive Gram forms on dense cyclic orbit maps determine a unique
unitary between their Hilbert completions. The orbit maps may have a kernel. -/
theorem wightman_cyclic_unique_unitary {A H K : Type*}
    [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (j₁ : A →ₗ[ℂ] H) (j₂ : A →ₗ[ℂ] K)
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂)
    (hGram : ∀ a b, ⟪j₁ a, j₁ b⟫_ℂ = ⟪j₂ a, j₂ b⟫_ℂ) :
    ∃! U : H ≃ₗᵢ[ℂ] K, ∀ a, U (j₁ a) = j₂ a := by
  sorry

/-- If two actions agree with left multiplication on their dense
vacuum orbits, the orbit unitary intertwines both actions there. -/
theorem wightman_cyclic_unitary_intertwines {A H K : Type*}
    [Mul A] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (j₁ : A →ₗ[ℂ] H) (j₂ : A →ₗ[ℂ] K)
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂)
    (hGram : ∀ a b, ⟪j₁ a, j₁ b⟫_ℂ = ⟪j₂ a, j₂ b⟫_ℂ)
    (act₁ : A → H → H) (act₂ : A → K → K)
    (hAct₁ : ∀ a b, act₁ a (j₁ b) = j₁ (a * b))
    (hAct₂ : ∀ a b, act₂ a (j₂ b) = j₂ (a * b)) :
    ∃ U : H ≃ₗᵢ[ℂ] K, (∀ a, U (j₁ a) = j₂ a) ∧
      ∀ a b, U (act₁ a (j₁ b)) = act₂ a (U (j₁ b)) := by
  sorry

end Coelestis.QuantumFieldTheory
