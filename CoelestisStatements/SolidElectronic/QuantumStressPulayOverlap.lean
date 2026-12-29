import CoelestisStatements.SolidElectronic.QuantumStress
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# BS-19 · Overlap derivative in generalized-eigenpair strain stress

A moving nonorthogonal coefficient basis gives the generalized pencil
`H(t) ψ(t) = E(t) S(t) ψ(t)`. Comparing its moving and reference equations
against the reference eigenvector gives the derivative of the real energy
with the correction `−E(t) S'(t)`. The hypothesis is a continuous supplied
eigenvector branch and unit overlap norm at the reference point. Applying
the result to a line in strain space gives the correction in `nmStress`.

This formalizes the overlap component of Pulay stress for a supplied
Hamiltonian and overlap. Construction of a branch, derivatives of
microscopic basis functions and total many-electron stress are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The generalized Hellmann–Feynman derivative with overlap correction, assuming a
continuous branch and normalization in the reference overlap metric. -/
theorem nm_generalized_hellmann_feynman
    (H S : ℝ → E →L[ℂ] E) (Ev : ℝ → ℝ) (ψ : ℝ → E)
    (t : ℝ) (H' S' : E →L[ℂ] E)
    (hH : HasDerivAt H H' t) (hS : HasDerivAt S S' t) (hψ : ContinuousAt ψ t)
    (hSymH : (H t : E →ₗ[ℂ] E).IsSymmetric) (hSymS : (S t : E →ₗ[ℂ] E).IsSymmetric)
    (hNorm : ⟪ψ t, S t (ψ t)⟫_ℂ = 1)
    (hEig : ∀ᶠ s in 𝓝 t, H s (ψ s) = (Ev s : ℂ) • S s (ψ s)) :
    HasDerivAt Ev (⟪ψ t, (H' - (Ev t : ℂ) • S') (ψ t)⟫_ℂ).re t := by
  sorry

/-- The supplied generalized eigenbranch gives the overlapping-basis stress
contracted with an arbitrary strain direction. -/
theorem nm_generalized_pulay_stress
    (H S : NMStrain → E →L[ℂ] E) (Ev : NMStrain → ℝ) (ψ : NMStrain → E)
    (DH DS : NMStrain →L[ℝ] E →L[ℂ] E)
    (hH : HasFDerivAt H DH 0) (hS : HasFDerivAt S DS 0) (hψ : ContinuousAt ψ 0)
    (hSymH : (H 0 : E →ₗ[ℂ] E).IsSymmetric) (hSymS : (S 0 : E →ₗ[ℂ] E).IsSymmetric)
    (hNorm : ⟪ψ 0, S 0 (ψ 0)⟫_ℂ = 1)
    (hEig : ∀ᶠ ε in 𝓝 0, H ε (ψ ε) = (Ev ε : ℂ) • S ε (ψ ε))
    (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω Ev Δ =
      (⟪ψ 0, (DH Δ - (Ev 0 : ℂ) • DS Δ) (ψ 0)⟫_ℂ).re / Ω := by
  sorry

end Coelestis.SolidElectronic
