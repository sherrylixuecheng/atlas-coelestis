import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# QF-09 · Unitary implementation of Wightman covariance

A symmetry action on test-algebra labels preserving the cyclic vacuum Gram
form acts by unitaries on the reconstructed Hilbert space. Multiplicativity
follows on the dense cyclic domain and extends by continuity. A fixed vacuum
label gives an invariant vacuum, and compatibility with label multiplication
gives covariance of the field action on the cyclic domain. For Wightman
distributions, Gram invariance is the input furnished by spacetime covariance.
Strong continuity and the translation spectrum condition remain separate.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Reconstruct a unitary group action from an action on cyclic orbit labels. -/
theorem wightman_unitary_covariance
    {G A H : Type*} [Monoid G] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j)
    (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ) :
    ∃ U : G →* (H ≃ₗᵢ[ℂ] H), ∀ g a, U g (j a) = j (ρ g a) := by
  sorry
/-- A vacuum label and left multiplication are transported by the same reconstructed action. -/
theorem wightman_field_covariance_on_orbit
    {G A H : Type*} [Monoid G] [MulOneClass A] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j)
    (act : A → H → H) (hAct : ∀ a b, act a (j b) = j (a * b))
    (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ)
    (hUnit : ∀ g, ρ g 1 = 1) (hMul : ∀ g a b, ρ g (a * b) = ρ g a * ρ g b) :
    ∃ U : G →* (H ≃ₗᵢ[ℂ] H), (∀ g, U g (j 1) = j 1) ∧
      ∀ g a b, U g (act a (j b)) = act (ρ g a) (U g (j b)) := by
  sorry
end Coelestis.QuantumFieldTheory
