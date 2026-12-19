import Mathlib

/-!
# QF-31 · Exact incoming evolution on an invariant eigenline

If both parts of the switched Hamiltonian preserve the free eigenline, the
incoming Schrödinger solution is an explicit phase on that line. In the
free-reference frame its limit in the infinite past is the free vector.
Dividing by the reference overlap cancels the phase for all times and all
positive switching rates. The endpoint is an eigenvector of the full
Hamiltonian. The model requires an invariant eigenline and does not address
adiabatic transitions between evolving eigenlines.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Integrated scalar interaction along the exponential incoming ramp. -/
noncomputable def gellMannLowIncomingPhase (ε : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * w * (↑(Real.exp (ε * t) / ε) : ℂ))

/-- Exact switched solution, incoming boundary condition, and overlap-normalized endpoint
on the common eigenline of the free and perturbing bounded Hamiltonians. -/
theorem gellMannLow_invariantLine_exact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    (H₀ W : V →L[ℂ] V) (reference : V →L[ℂ] ℂ) (v : V) (E₀ w : ℂ)
    (hFree : H₀ v = E₀ • v) (hW : W v = w • v) (hRef : reference v = 1)
    (ε : ℝ) (hε : 0 < ε) :
    let ψ (t : ℝ) := gellMannLowIncomingPhase ε w t • v
    Tendsto ψ atBot (𝓝 v) ∧
      (∀ t, ∃ d : V, HasDerivAt ψ d t ∧ Complex.I • d =
        H₀ (ψ t) + (↑(Real.exp (ε * t)) : ℂ) • W (ψ t) - E₀ • ψ t) ∧
      (∀ t, reference (ψ t) ≠ 0 ∧ (reference (ψ t))⁻¹ • ψ t = v) ∧
      (H₀ + W) v = (E₀ + w) • v := by
  sorry
end Coelestis.QuantumFieldTheory
