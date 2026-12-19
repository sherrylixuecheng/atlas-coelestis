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
  have hNorm : ∀ a, ‖j₂ a‖ = ‖j₁ a‖ := by
    intro a
    have h := congrArg (RCLike.re : ℂ → ℝ) (hGram a a)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (j₁ a), norm_nonneg (j₂ a)]
  let V := j₂.extendOfIsometry h₁ hNorm
  have hV (a : A) : V (j₁ a) = j₂ a := j₂.extendOfIsometry_eq h₁ hNorm a
  have hSurj : Function.Surjective V := by
    intro y
    have hClosed : IsClosed (Set.range V) := V.isometry.isClosedEmbedding.isClosed_range
    have hSub : Set.range j₂ ⊆ Set.range V := by
      rintro _ ⟨a, rfl⟩
      exact ⟨j₁ a, hV a⟩
    exact (closure_minimal hSub hClosed) (h₂ y)
  let U := LinearIsometryEquiv.ofSurjective V hSurj
  refine ⟨U, hV, fun U' hU' => ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  exact h₁.induction_on (p := fun y => U' y = U y) x
    (isClosed_eq U'.continuous U.continuous) fun a => (hU' a).trans (hV a).symm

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
  obtain ⟨U, hU, _⟩ := wightman_cyclic_unique_unitary j₁ j₂ h₁ h₂ hGram
  exact ⟨U, hU, fun a b => by rw [hAct₁, hU, hU, hAct₂]⟩
end Coelestis.QuantumFieldTheory
