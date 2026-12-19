import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# Gell–Mann–Low endpoint limit (QF-137, supplement to QF-31)

At unit coupling, write the incoming switched state as its scalar reference overlap
times the normalized state. Use units with ħ = 1. Given the exact endpoint switching
identity (Molinari, arXiv:math-ph/0612030, Eq. 13, incoming sign), the product rule and
reference projection give an eigenvector in the limit if the normalized state
converges and its coupling derivative multiplied by the switching rate vanishes.

This is the endpoint implication for bounded complex Hamiltonians, including
finite-dimensional ones. Construction of the propagator, the endpoint switching
identity from Schrödinger evolution, control of the scaled derivative from physical
assumptions, and identification of the limiting eigenvalue as the ground energy
remain outside this result.
-/

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A normalized incoming endpoint is an eigenvector in the adiabatic limit, under
the exact unnormalized switching identity and decay of the scaled shape derivative.
Here `overlap ε g • normalized ε g` is the incoming state, `reference` is its overlap
functional, and `freeEnergy` is the initial eigenvalue. -/
theorem gellMannLow_endpoint_eigenvector
    (H : E →L[ℂ] E) (reference : E →L[ℂ] ℂ) (freeEnergy : ℂ)
    (overlap : ℝ → ℝ → ℂ) (normalized : ℝ → ℝ → E)
    (overlapDeriv : ℝ → ℂ) (shapeDeriv : ℝ → E)
    (rawDeriv : ℝ → E) (limitState : E)
    (hEndpoint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      overlap ε 1 ≠ 0 ∧ reference (normalized ε 1) = 1 ∧
      HasDerivAt (overlap ε) (overlapDeriv ε) 1 ∧
      HasDerivAt (normalized ε) (shapeDeriv ε) 1 ∧
      HasDerivAt (fun g => overlap ε g • normalized ε g) (rawDeriv ε) 1 ∧
      (Complex.I * (ε : ℂ)) • rawDeriv ε =
        H (overlap ε 1 • normalized ε 1) - freeEnergy • (overlap ε 1 • normalized ε 1))
    (hLimit : Tendsto (fun ε => normalized ε 1) (𝓝[>] (0 : ℝ)) (𝓝 limitState))
    (hShape : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) • shapeDeriv ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    reference limitState = 1 ∧ limitState ≠ 0 ∧
      H limitState = reference (H limitState) • limitState := by
  sorry

end Coelestis.QuantumFieldTheory
