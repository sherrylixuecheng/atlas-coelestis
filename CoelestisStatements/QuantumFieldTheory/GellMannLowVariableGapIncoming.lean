import Mathlib

/-!
# QF-125 · Adiabatic estimate for a two-band Hamiltonian with variable gap

Setting: a unital C⋆-algebra `A` (for example the bounded operators on a Hilbert space).
`P t` is a twice differentiable path of self-adjoint idempotents and the Hamiltonian
`H t = a t • P t + (a t + g t) • (1 - P t)` has two bands separated by a gap `g t ≥ δ > 0`.
The physical evolution solves the Schrödinger equation `ε U' = -i H U` with `U 0 = 1`, where
`ε > 0` is the adiabatic parameter. The comparison evolution `Y` solves
`Y' = Y (i H / ε - K)` with `Y 0 = 1`, where `K = P' P - P P'` is Kato's generator.

Assumptions: the gap derivative is continuous and bounded, `P''` is continuous, and both
`P'` and `P''` decay like `D e^{-t}` on the half-line `t ≥ 0`.

Conclusions, all derived rather than assumed: `U t` and `Y t` are unitary, `Y` transports the
band projection (`Y t P t = P 0 Y t`), the leakage `‖(1 - P t) U t P 0‖` out of the initial
band is `O(ε)` uniformly in `t` with an explicit constant, and `Y t U t` has a limit `L` as
`t → ∞` with `‖L - 1‖ = O(ε)`.

Proof sketch: `P² = P` and `P* = P` give `P' P + P P' = P'` and a skew-adjoint `K` with
`[K, P] = P'`. Unitarity follows because `U* U` and `Y Y*` have zero derivative and the
complementary paths `1 - U U*`, `1 - Y* Y` are continuous paths of projections starting at
`0`, whose norms take only the values `0` and `1`. Transport follows because `Y P Y*` has zero
derivative. With `X = g⁻¹ P'`, `[H, X] = K`, so integrating `Y X U` by parts gives the
finite-time bound and, on the half-line, the incoming comparison limit.

Not covered: general (more than two band) spectra with a gap, and the existence of `U` and
`Y`, which are supplied as solutions. Catalogue id: QF-125 (QF-125.2); related parent QF-31.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Adiabatic estimate for a two-band Hamiltonian with a variable gap on the half-line: the
evolutions are unitary, the comparison evolution transports the band projection, the leakage
out of the initial band is `O(ε)` uniformly in time, and `Y U` has a limit within `O(ε)` of `1`. -/
theorem gellMannLow_variableGap_adiabatic {A : Type*} [CStarAlgebra A]
    (U Y P dP ddP : ℝ → A) (a g dg : ℝ → ℝ) (δ ε D M : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hProj : ∀ t, IsStarProjection (P t))
    (hGap : ∀ t, δ ≤ g t) (hGapDeriv : ∀ t, HasDerivAt g (dg t) t)
    (hGapDerivCont : Continuous dg) (hGapDerivBound : ∀ t, |dg t| ≤ M)
    (hdP : ∀ t, HasDerivAt P (dP t) t) (hddP : ∀ t, HasDerivAt dP (ddP t) t)
    (hddPCont : Continuous ddP)
    (hdPDecay : ∀ t ∈ Ici (0 : ℝ), ‖dP t‖ ≤ D * Real.exp (-t))
    (hddPDecay : ∀ t ∈ Ici (0 : ℝ), ‖ddP t‖ ≤ D * Real.exp (-t))
    (hU₀ : U 0 = 1) (hY₀ : Y 0 = 1) :
    let H : ℝ → A := fun t => a t • P t + (a t + g t) • (1 - P t)
    let K : ℝ → A := fun t => dP t * P t - P t * dP t
    let X : ℝ → A := fun t => (g t)⁻¹ • dP t
    let R : ℝ → A := fun t =>
      (-(dg t) / g t ^ 2) • dP t + (g t)⁻¹ • ddP t - K t * X t
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt U (-((Complex.I / (ε : ℂ)) • (H t * U t))) t) →
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt Y (Y t * ((Complex.I / (ε : ℂ)) • H t - K t)) t) →
    (∀ t ∈ Ici (0 : ℝ), U t ∈ unitary A ∧ Y t ∈ unitary A ∧ Y t * P t = P 0 * Y t ∧
        ‖(1 - P t) * U t * P 0‖ ≤ ε * (‖X 0‖ + ‖X t‖ + ∫ s in Ioi (0 : ℝ), ‖R s‖)) ∧
      ∃ L : A, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
        ‖L - 1‖ ≤ ε * (‖X 0‖ + ∫ s in Ioi (0 : ℝ), ‖R s‖) := by
  sorry

end Coelestis.QuantumFieldTheory
