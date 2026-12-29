import CoelestisStatements.QuantumFieldTheory.WightmanCyclicUniqueness
import CoelestisStatements.QuantumFieldTheory.WightmanUnitaryCovariance
import CoelestisStatements.QuantumFieldTheory.WightmanStrongContinuity

/-!
# QF-241 · Covariant uniqueness of cyclic Wightman reconstruction

Two dense complex-linear orbit maps into Hilbert spaces realize a common
Gram form. A linear symmetry action on the labels that preserves this form
has unique unitary implementations in both spaces. The canonical cyclic
unitary matches the labeled vectors and intertwines both implementations on
the completed Hilbert spaces. For a topological group, continuity of the
common diagonal orbit coefficients at the identity makes both implementations
strongly continuous. The orbit maps and the action on labels are supplied.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Equal cyclic Gram data and one Gram-preserving action on labels determine
the two unitary implementations and their canonical unitary intertwiner. -/
theorem wightman_covariant_cyclic_unique {G A H K : Type*}
    [Monoid G] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j₁ : A →ₗ[ℂ] H) (j₂ : A →ₗ[ℂ] K)
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂)
    (hGram : ∀ a b, ⟪j₁ a, j₁ b⟫_ℂ = ⟪j₂ a, j₂ b⟫_ℂ)
    (hCov : ∀ g a b, ⟪j₁ (ρ g a), j₁ (ρ g b)⟫_ℂ = ⟪j₁ a, j₁ b⟫_ℂ) :
    ∃! T : (G →* (H ≃ₗᵢ[ℂ] H)) × (G →* (K ≃ₗᵢ[ℂ] K)) × (H ≃ₗᵢ[ℂ] K),
      (∀ g a, T.1 g (j₁ a) = j₁ (ρ g a)) ∧
      (∀ g a, T.2.1 g (j₂ a) = j₂ (ρ g a)) ∧
      (∀ a, T.2.2 (j₁ a) = j₂ a) ∧
      ∀ g x, T.2.2 (T.1 g x) = T.2.1 g (T.2.2 x) := by
  sorry

/-- Continuity of the common diagonal cyclic coefficients at the identity
makes the two uniquely intertwined representations strongly continuous. -/
theorem wightman_covariant_cyclic_unique_strongly_continuous {G A H K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j₁ : A →ₗ[ℂ] H) (j₂ : A →ₗ[ℂ] K)
    (h₁ : DenseRange j₁) (h₂ : DenseRange j₂)
    (hGram : ∀ a b, ⟪j₁ a, j₁ b⟫_ℂ = ⟪j₂ a, j₂ b⟫_ℂ)
    (hCov : ∀ g a b, ⟪j₁ (ρ g a), j₁ (ρ g b)⟫_ℂ = ⟪j₁ a, j₁ b⟫_ℂ)
    (hCoeff : ∀ a, ContinuousAt (fun g => ⟪j₁ (ρ g a), j₁ a⟫_ℂ) 1) :
    ∃! T : (G →* (H ≃ₗᵢ[ℂ] H)) × (G →* (K ≃ₗᵢ[ℂ] K)) × (H ≃ₗᵢ[ℂ] K),
      (∀ g a, T.1 g (j₁ a) = j₁ (ρ g a)) ∧
      (∀ g a, T.2.1 g (j₂ a) = j₂ (ρ g a)) ∧
      (∀ a, T.2.2 (j₁ a) = j₂ a) ∧
      (∀ g x, T.2.2 (T.1 g x) = T.2.1 g (T.2.2 x)) ∧
      (∀ x : H, Continuous (fun g => T.1 g x)) ∧
      ∀ y : K, Continuous (fun g => T.2.1 g y) := by
  sorry

end Coelestis.QuantumFieldTheory
