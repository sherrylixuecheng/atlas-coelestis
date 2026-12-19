import CoelestisStatements.QuantumFieldTheory.GellMannLowIncomingPropagator
import CoelestisStatements.QuantumFieldTheory.GellMannLowEndpoint

/-!
# QF-31 · Incoming propagator meets the Gell-Mann–Low endpoint theorem

Glue between `GellMannLowIncomingPropagator` and QF-137 (`gellMannLow_endpoint_eigenvector`).
For each switching rate `ε > 0`, the incoming state `S_{ε,g} Φ₀` comes from the switched
dynamics. Its exact switching identity at `g = 1` is the input of QF-137, proved in
`gellMannLow_incoming_identity`. The overlap is `⟨Φ₀, S_{ε,g} Φ₀⟩` and the normalized state is
`S_{ε,g} Φ₀ / ⟨Φ₀, S_{ε,g} Φ₀⟩`. The remaining hypotheses concern only the limit `ε → 0`:
- the overlap at unit coupling is eventually nonzero;
- the normalized state converges;
- `i ε` times its coupling derivative tends to zero.
The limit is then an eigenvector of `H₀ + V`.

Not covered: these `ε → 0` hypotheses themselves, and identification of the limit as the
ground state. Catalogue: QF-31, using QF-137.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Gell-Mann–Low, finite-dimensional or bounded form.** Build the incoming states from the
switched dynamics. If the overlap-normalized state at unit coupling converges as `ε → 0`, and
`i ε` times its coupling derivative vanishes, then the limit is an eigenvector of `H₀ + V`. -/
theorem gellMannLow_incoming_endpoint_eigenvector [Nontrivial E] (H₀ V : E →L[ℂ] E)
    (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℂ) (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀)
    (U : ℝ → ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ ε, 0 < ε → ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U ε g t t₀))
    (S : ℝ → ℝ → E →L[ℂ] E)
    (hS : ∀ ε, 0 < ε → ∀ g, 0 < g → Tendsto (fun t₀ => U ε g 0 t₀) atBot (𝓝 (S ε g)))
    (ψ : E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪Φ₀, S ε 1 Φ₀⟫_ℂ ≠ 0)
    (hLimit : Tendsto (fun ε => (⟪Φ₀, S ε 1 Φ₀⟫_ℂ)⁻¹ • S ε 1 Φ₀) (𝓝[>] (0 : ℝ)) (𝓝 ψ))
    (hShape : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) •
        deriv (fun g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) 1) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ⟪Φ₀, ψ⟫_ℂ = 1 ∧ ψ ≠ 0 ∧ (H₀ + V) ψ = ⟪Φ₀, (H₀ + V) ψ⟫_ℂ • ψ := by
  sorry

end Coelestis.QuantumFieldTheory
