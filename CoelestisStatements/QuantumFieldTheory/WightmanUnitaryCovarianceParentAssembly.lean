import CoelestisStatements.QuantumFieldTheory.WightmanUnitaryCovariance
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
set_option autoImplicit false
open scoped InnerProductSpace
namespace Coelestis.QuantumFieldTheory
theorem qf09_covariance_parent {G A H : Type*} [Monoid G] [AddCommGroup A] [Module ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j) (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ) : ∃ U : G →* (H ≃ₗᵢ[ℂ] H), ∀ g a, U g (j a) = j (ρ g a) := by
  exact wightman_unitary_covariance ρ j hj hGram
end Coelestis.QuantumFieldTheory
