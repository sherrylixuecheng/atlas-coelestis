import Mathlib

/-!
# QF-33 · Exact Ward identity after a norm-convergent regulator limit

At fixed external momenta, compare all regulated propagators in a common
normed algebra and all regulated vertices in a common normed vector space.
The finite-transfer Ward identity is stable under norm convergence of the
propagators and vertices whenever the two limiting propagators are units.
An eventual regulator identity suffices. Inversion is continuous at the
limiting units, so separate convergence of inverse kernels is unnecessary.
The interacting regulator family and its norm limits are inputs.
-/

set_option autoImplicit false

open Filter
open scoped Topology Ring

namespace Coelestis.QuantumFieldTheory

/-- A contracted Ward identity passes to the limit through inversion at both external legs. -/
theorem ward_norm_limit
    {ι A V : Type*} [NormedRing A] [HasSummableGeomSeries A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι} [l.NeBot]
    (contract : V →L[ℝ] A) (K₁ K₂ : ι → A) (Γ : ι → V)
    (S₁ S₂ : Aˣ) (γ : V)
    (h₁ : Tendsto K₁ l (𝓝 (S₁ : A))) (h₂ : Tendsto K₂ l (𝓝 (S₂ : A)))
    (hΓ : Tendsto Γ l (𝓝 γ))
    (hWard : ∀ᶠ i in l, contract (Γ i) = (K₂ i)⁻¹ʳ - (K₁ i)⁻¹ʳ) :
    contract γ = (↑(S₂⁻¹) : A) - (↑(S₁⁻¹) : A) := by
  sorry

end Coelestis.QuantumFieldTheory
