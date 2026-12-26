import CoelestisStatements.QuantumFieldTheory.GellMannLowEndpoint

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# QF-92, QF-146 · The shape condition is equivalent to the eigenvector conclusion

Setting: that of `gellMannLow_endpoint_eigenvector`, with the unit normalization of the incoming
state holding near coupling one and not only at one.

* `gellMannLow_shape_iff_eigenvector`: once the normalized state converges, decay of the scaled
  shape derivative holds if and only if the limit is an eigenvector. So the hypothesis cannot be
  weakened within this argument, and it is not implied by convergence.
* `gellMannLow_witness_not_eigenvector`: the limiting vector of the explicit three-level model in
  the catalogue notes is not an eigenvector. That the adiabatic limit of that model is
      this vector is
  proved on paper only and is not part of this file.

Proof idea: the exact residual identity expresses `H n - ⟨Φ₀, H n⟩ n` as the scaled shape
derivative, because the reference functional kills a derivative at constant normalization.

Catalogue ids QF-92, QF-146. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter

open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- **QF-92 · The shape condition is necessary and sufficient.** -/
theorem gellMannLow_shape_iff_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (reference : E →L[ℂ] ℂ) (freeEnergy : ℂ)
    (overlap : ℝ → ℝ → ℂ) (normalized : ℝ → ℝ → E)
    (overlapDeriv : ℝ → ℂ) (shapeDeriv rawDeriv : ℝ → E) (limitState : E)
    (hEndpoint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      overlap ε 1 ≠ 0 ∧ (∀ᶠ g in 𝓝 (1 : ℝ), reference (normalized ε g) = 1) ∧
      HasDerivAt (overlap ε) (overlapDeriv ε) 1 ∧
      HasDerivAt (normalized ε) (shapeDeriv ε) 1 ∧
      HasDerivAt (fun g => overlap ε g • normalized ε g) (rawDeriv ε) 1 ∧
      (Complex.I * (ε : ℂ)) • rawDeriv ε =
        H (overlap ε 1 • normalized ε 1) - freeEnergy • (overlap ε 1 • normalized ε 1))
    (hLimit : Tendsto (fun ε => normalized ε 1) (𝓝[>] (0 : ℝ)) (𝓝 limitState)) :
    Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) • shapeDeriv ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
      H limitState = reference (H limitState) • limitState := by
  sorry

/-- **QF-146 · The limiting vector of the three-level model is not an eigenvector.** With
`a = log (3/2) - 1`, the vector `(1, √3/2, -1/2)` satisfies no eigenvalue equation for the
Hamiltonian
with first diagonal entry `a` and lower block `[[0, √3], [√3, 2]]`. -/
theorem gellMannLow_witness_not_eigenvector :
    ¬ ∃ E : ℝ,
      (Real.log (3 / 2) - 1) * 1 = E * 1 ∧
      √3 * (-1 / 2) = E * (√3 / 2) ∧
      √3 * (√3 / 2) + 2 * (-1 / 2) = E * (-1 / 2) := by
  sorry

end Coelestis.QuantumFieldTheory
