import Coelestis.QuantumFieldTheory.WightmanCyclicUniqueness

open Coelestis.QuantumFieldTheory


open scoped InnerProductSpace

example : ∃! U : ℂ ≃ₗᵢ[ℂ] ℂ, ∀ a, U a = a := by
  have h : DenseRange (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := denseRange_id
  exact wightman_cyclic_unique_unitary _ _ h h (by simp)

/-- Two different cyclic realizations with equal Gram data: `j₁ = id` and `j₂ = i · id`.
The unique intertwiner is multiplication by `i`; known answer `U 1 = i`. -/
example : ∃! U : ℂ ≃ₗᵢ[ℂ] ℂ, ∀ a, U a = Complex.I * a := by
  have h₁ : DenseRange (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := denseRange_id
  have h₂ : DenseRange (Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    apply Function.Surjective.denseRange
    intro z
    refine ⟨-Complex.I * z, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, ← mul_assoc]
    simp
  simpa using wightman_cyclic_unique_unitary _ _ h₁ h₂ (fun a b => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, inner_smul_right,
      ← mul_assoc, Complex.conj_I]
    simp)
