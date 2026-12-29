import Mathlib

/-!
# QF-31 · Ground-state reference overlap from a free gap and a small perturbation

The free reference is a unit eigenvector. The free Hamiltonian has a
positive Rayleigh gap on its orthogonal complement. The interacting state
is a unit Rayleigh minimizer for the sum of the free Hamiltonian and a
bounded perturbation. Decomposition along the free reference bounds the
free energy excess from below by the gap times the perpendicular weight.
The variational comparison with the free reference bounds that excess
above by twice the perturbation norm. In particular, a perturbation of
norm below half the free gap makes the endpoint overlap nonzero.

This supplies an endpoint hypothesis for intermediate normalization.
Existence of a minimizer and the dynamical adiabatic limit are separate
steps. For the role of this overlap in Gell–Mann–Low normalization, see
Molinari, arXiv:math-ph/0612030, equation (4).
-/

set_option autoImplicit false

open Complex
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem gellMannLow_rayleigh_overlap_bound (H₀ V : E →L[ℂ] E)
    (hSelf : IsSelfAdjoint H₀) (φ ψ : E) (E₀ gap : ℝ)
    (hgap : 0 < gap) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hEigen : H₀ φ = (E₀ : ℂ) • φ)
    (hCoercive : ∀ x : E, ⟪φ, x⟫_ℂ = 0 →
      (E₀ + gap) * ‖x‖ ^ 2 ≤ (⟪x, H₀ x⟫_ℂ).re)
    (hMin : ∀ x : E, ‖x‖ = 1 →
      (⟪ψ, (H₀ + V) ψ⟫_ℂ).re ≤ (⟪x, (H₀ + V) x⟫_ℂ).re) :
    1 - 2 * ‖V‖ / gap ≤ ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  sorry

theorem gellMannLow_rayleigh_overlap_ne_zero (H₀ V : E →L[ℂ] E)
    (hSelf : IsSelfAdjoint H₀) (φ ψ : E) (E₀ gap : ℝ)
    (hgap : 0 < gap) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hEigen : H₀ φ = (E₀ : ℂ) • φ)
    (hCoercive : ∀ x : E, ⟪φ, x⟫_ℂ = 0 →
      (E₀ + gap) * ‖x‖ ^ 2 ≤ (⟪x, H₀ x⟫_ℂ).re)
    (hMin : ∀ x : E, ‖x‖ = 1 →
      (⟪ψ, (H₀ + V) ψ⟫_ℂ).re ≤ (⟪x, (H₀ + V) x⟫_ℂ).re)
    (hSmall : 2 * ‖V‖ < gap) :
    ⟪φ, ψ⟫_ℂ ≠ 0 := by
  sorry

end Coelestis.QuantumFieldTheory
