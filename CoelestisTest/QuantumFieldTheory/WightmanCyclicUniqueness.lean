import Coelestis.QuantumFieldTheory.WightmanCyclicUniqueness

open Coelestis.QuantumFieldTheory


open scoped InnerProductSpace

example : ∃! U : ℂ ≃ₗᵢ[ℂ] ℂ, ∀ a, U a = a := by
  have h : DenseRange (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := denseRange_id
  exact wightman_cyclic_unique_unitary _ _ h h (by simp)
