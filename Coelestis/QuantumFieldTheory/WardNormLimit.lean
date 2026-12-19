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
  have hLeft : Tendsto (fun i => contract (Γ i)) l (𝓝 (contract γ)) :=
    contract.continuous.continuousAt.tendsto.comp hΓ
  have hInv₁ : Tendsto (fun i => (K₁ i)⁻¹ʳ) l (𝓝 (↑(S₁⁻¹) : A)) := by
    simpa only [Function.comp_def, Ring.inverse_unit] using
      (NormedRing.inverse_continuousAt S₁).tendsto.comp h₁
  have hInv₂ : Tendsto (fun i => (K₂ i)⁻¹ʳ) l (𝓝 (↑(S₂⁻¹) : A)) := by
    simpa only [Function.comp_def, Ring.inverse_unit] using
      (NormedRing.inverse_continuousAt S₂).tendsto.comp h₂
  exact tendsto_nhds_unique (hLeft.congr' hWard) (hInv₂.sub hInv₁)

end Coelestis.QuantumFieldTheory
