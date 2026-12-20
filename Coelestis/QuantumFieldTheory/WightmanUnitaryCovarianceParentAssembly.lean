import Coelestis.QuantumFieldTheory.WightmanUnitaryCovariance
set_option autoImplicit false
open scoped InnerProductSpace
namespace Coelestis.QuantumFieldTheory
/-- Human reference: the Wightman reconstruction/Gram-form construction is
developed in Streater--Wightman, *PCT, Spin and Statistics, and All That*,
https://doi.org/10.1007/978-3-662-12915-6. -/
theorem qf09_covariance_parent {G A H : Type*} [Monoid G] [AddCommGroup A] [Module ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j) (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ) : ∃ U : G →* (H ≃ₗᵢ[ℂ] H), ∀ g a, U g (j a) = j (ρ g a) := wightman_unitary_covariance ρ j hj hGram
end Coelestis.QuantumFieldTheory
