import Coelestis.QuantumFieldTheory.WightmanCyclicUniqueness
import Coelestis.QuantumFieldTheory.WightmanUnitaryCovariance
import Coelestis.QuantumFieldTheory.WightmanStrongContinuity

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

private theorem wightman_implementations_equal {G A H : Type*}
    [Monoid G] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : A →ₗ[ℂ] H) (hj : DenseRange j) (ρ : G →* (A ≃ₗ[ℂ] A))
    (U V : G →* (H ≃ₗᵢ[ℂ] H))
    (hU : ∀ g a, U g (j a) = j (ρ g a)) (hV : ∀ g a, V g (j a) = j (ρ g a)) :
    U = V := by
  apply MonoidHom.ext
  intro g
  apply LinearIsometryEquiv.ext
  intro x
  exact hj.induction_on (p := fun y => U g y = V g y) x
    (isClosed_eq (U g).continuous (V g).continuous) (fun a => (hU g a).trans (hV g a).symm)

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
  have hCov₂ (g : G) (a b : A) :
      ⟪j₂ (ρ g a), j₂ (ρ g b)⟫_ℂ = ⟪j₂ a, j₂ b⟫_ℂ :=
    (hGram (ρ g a) (ρ g b)).symm.trans ((hCov g a b).trans (hGram a b))
  obtain ⟨U₁, hU₁⟩ := wightman_unitary_covariance ρ j₁ h₁ hCov
  obtain ⟨U₂, hU₂⟩ := wightman_unitary_covariance ρ j₂ h₂ hCov₂
  obtain ⟨V, hV, hUnique⟩ := wightman_cyclic_unique_unitary j₁ j₂ h₁ h₂ hGram
  have hIntertwine (g : G) (x : H) : V (U₁ g x) = U₂ g (V x) := by
    refine h₁.induction_on (p := fun y => V (U₁ g y) = U₂ g (V y)) x
      (isClosed_eq (V.continuous.comp (U₁ g).continuous) ((U₂ g).continuous.comp V.continuous)) ?_
    intro a
    rw [hU₁, hV, hV, hU₂]
  refine ⟨(U₁, U₂, V), ⟨hU₁, hU₂, hV, hIntertwine⟩, ?_⟩
  rintro ⟨U₁', U₂', V'⟩ ⟨hU₁', hU₂', hV', _⟩
  exact Prod.ext (wightman_implementations_equal j₁ h₁ ρ _ _ hU₁' hU₁)
    (Prod.ext (wightman_implementations_equal j₂ h₂ ρ _ _ hU₂' hU₂) (hUnique V' hV'))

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
  obtain ⟨T, ⟨hU₁, hU₂, hV, hIntertwine⟩, hUnique⟩ :=
    wightman_covariant_cyclic_unique ρ j₁ j₂ h₁ h₂ hGram hCov
  have hStrong₁ : ∀ x : H, Continuous (fun g => T.1 g x) := by
    apply wightman_strong_continuity T.1 j₁ h₁
    intro a
    simpa only [hU₁] using hCoeff a
  have hStrong₂ (y : K) : Continuous (fun g => T.2.1 g y) := by
    have h := T.2.2.continuous.comp (hStrong₁ (T.2.2.symm y))
    change Continuous (fun g => T.2.2 (T.1 g (T.2.2.symm y))) at h
    simpa only [hIntertwine, LinearIsometryEquiv.apply_symm_apply] using h
  refine ⟨T, ⟨hU₁, hU₂, hV, hIntertwine, hStrong₁, hStrong₂⟩, ?_⟩
  rintro T' ⟨hU₁', hU₂', hV', hIntertwine', _⟩
  exact hUnique T' ⟨hU₁', hU₂', hV', hIntertwine'⟩

end Coelestis.QuantumFieldTheory
