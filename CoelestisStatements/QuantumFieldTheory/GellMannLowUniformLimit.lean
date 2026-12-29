import CoelestisStatements.QuantumFieldTheory.GellMannLowIncomingPropagator

/-!
# QF-31 · Gell-Mann–Low theorem: an existing adiabatic limit is an eigenvector

Theory (Gell-Mann and Low 1951; exact-identity route of Molinari 2007). Units with ħ = 1.
Let `H₀` and `V` be bounded operators on a complex Hilbert space `E` (finite-dimensional spaces
included), `H₀` self-adjoint, and `H₀ Φ₀ = E₀ Φ₀`. Switch the interaction on as
`g exp (-ε |t|) V` with `ε > 0`, and let `S_{ε,g} = U_{ε,g}(0, -∞)` be the incoming
propagator of QF-91. The overlap-normalized state is
`ψ_ε(g) = S_{ε,g} Φ₀ / ⟨Φ₀, S_{ε,g} Φ₀⟩`. The theorem says: if `ψ_ε(g)` has a limit `ψ(g)` as
`ε → 0`, then `ψ(g)` is an eigenvector of `H₀ + g V`.

Version (reading of "has a limit"): the limit exists uniformly in the coupling on a one-sided
interval `[g₀, g₀ + δ]`, `δ > 0`, and the overlap is nonzero there for all small `ε`. The
conclusion is drawn at `g₀`; unit coupling is `g₀ = 1`. The coupling derivative is not assumed
to be controlled: its vanishing in the limit is derived. Convergence at the single coupling
`g₀` alone is not enough for this argument, and no rigorous proof from pointwise convergence is
known to us; see the catalogue note.

Proof sketch.
* The exact identity of QF-91, `i ε g ∂_g (S_g Φ₀) = (H₀ + g V - E₀) S_g Φ₀`, and the quotient
  rule give `i ε ∂_g ψ_ε(g) = Q(g, ψ_ε(g))` with the residual
  `Q(g, x) = g⁻¹ ((H₀ + g V) x - ⟨Φ₀, (H₀ + g V) x⟩ x)` (the reference energy drops out).
* Uniform convergence makes `ψ` continuous on the interval, so `Q(g, ψ_ε(g))` stays within `θ`
  of `q = Q(g₀, ψ(g₀))` on a short interval `[g₀, g₀ + η]` for all small `ε`.
* The mean value inequality applied to `ψ_ε(g) - (g - g₀)(i ε)⁻¹ q` gives
  `η ‖q‖ ≤ ε ‖ψ_ε(g₀ + η) - ψ_ε(g₀)‖ + η θ`. The first term tends to zero with `ε`, so
  `‖q‖ ≤ θ` for every `θ > 0`, hence `q = 0`: `ψ(g₀)` is an eigenvector with eigenvalue
  `⟨Φ₀, (H₀ + g₀ V) ψ(g₀)⟩`.

Not covered: existence of the limit (it needs a gap condition; see the adiabatic results
QF-124, QF-125 and ES-08), identification of the limit with the ground state, unbounded
Hamiltonians and field-theoretic versions.

Catalogue: QF-31.1, using QF-91.3. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Gell-Mann–Low theorem (bounded or finite-dimensional form).** Build the incoming states
`S_{ε,g} Φ₀` from the `exp (-ε |t|)`-switched dynamics. If the overlap-normalized states converge
as `ε → 0`, uniformly for couplings in `[g₀, g₀ + δ]`, with nonzero overlap there for all small
`ε`, then the limit at `g₀` is a nonzero eigenvector of `H₀ + g₀ V` normalized by
`⟨Φ₀, ψ(g₀)⟩ = 1`. No control of the coupling derivative is assumed. -/
theorem gellMannLow_eigenvector_of_uniform_limit [Nontrivial E] (H₀ V : E →L[ℂ] E)
    (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℂ) (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀)
    (U : ℝ → ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ ε, 0 < ε → ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U ε g t t₀))
    (S : ℝ → ℝ → E →L[ℂ] E)
    (hS : ∀ ε, 0 < ε → ∀ g, 0 < g → Tendsto (fun t₀ => U ε g 0 t₀) atBot (𝓝 (S ε g)))
    {g₀ δ : ℝ} (hg₀ : 0 < g₀) (hδ : 0 < δ) (ψ : ℝ → E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ Icc g₀ (g₀ + δ), ⟪Φ₀, S ε g Φ₀⟫_ℂ ≠ 0)
    (hLimit : TendstoUniformlyOn (fun ε g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) ψ
      (𝓝[>] (0 : ℝ)) (Icc g₀ (g₀ + δ))) :
    ⟪Φ₀, ψ g₀⟫_ℂ = 1 ∧ ψ g₀ ≠ 0 ∧
      (H₀ + (g₀ : ℂ) • V) (ψ g₀) = ⟪Φ₀, (H₀ + (g₀ : ℂ) • V) (ψ g₀)⟫_ℂ • ψ g₀ := by
  sorry

end Coelestis.QuantumFieldTheory
