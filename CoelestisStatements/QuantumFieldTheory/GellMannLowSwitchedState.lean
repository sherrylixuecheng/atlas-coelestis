import CoelestisStatements.QuantumFieldTheory.GellMannLowIncomingPropagator

/-!
# QF-31 · The incoming adiabatically switched state: existence and uniqueness

Units with ħ = 1. Let `H₀` and `W` be bounded operators on a complex Hilbert space `E`
(finite-dimensional spaces, where `E →L[ℂ] E` is the matrix algebra, are included), with `H₀`
self-adjoint. In the Gell-Mann–Low setting `Φ₀` is an eigenvector of `H₀` with real eigenvalue
`E₀`. Switch the interaction on as `H(t) = H₀ + exp (ε t) W` with a fixed rate `ε > 0`, for all
real `t`. Existence and uniqueness below hold for every vector `Φ₀` and real `E₀`; the eigenvector
property is what makes the incoming condition physical: for `W = 0` and `H₀ Φ₀ = E₀ Φ₀` the state
is the constant `Φ₀`, that is `ψ_S(t) = exp (-i E₀ t) Φ₀`.

The state is written in the frame with the free reference energy subtracted, as in the
Gell-Mann–Low switching identity: `ψ(t) = exp (i E₀ t) ψ_S(t)`, where `ψ_S` solves the
Schrödinger equation `i ψ_S' = H(t) ψ_S`. So `ψ` solves
`i ψ' = H₀ ψ + exp (ε t) W ψ - E₀ ψ`. The incoming condition is the interaction-picture limit
`exp (i (H₀ - E₀) t) ψ(t) → Φ₀` as `t → -∞` (`IsIncomingSwitchedState`).

Results:
- `globalIncomingPropagator_exists`: in a complete normed algebra, a continuous generator with
  `‖A t‖ ≤ M exp (ε t)` on the whole line has a propagator `U(t, -∞)` on all of `ℝ`, with
  `‖U(t, -∞) - 1‖ ≤ exp (M exp (ε t) / ε) - 1`. This is the sum of the Dyson-series terms
  `(M exp (ε t) / ε)ⁿ / n!` with `n ≥ 1`.
- `incomingSwitchedState_exists`: the incoming state exists, with
  `‖exp (i (H₀ - E₀) t) ψ(t) - Φ₀‖ ≤ (exp (‖W‖ exp (ε t) / ε) - 1) ‖Φ₀‖`.
- `incomingSwitchedState_unique`: it is unique.
- `incomingSwitchedState_existsUnique`: both together.
- `incomingSwitchedState_endpoint_eigenvector`: the incoming states, one for each `ε`, feed
  the endpoint theorem QF-85. If the overlap with `Φ₀` at unit coupling (time `0`) is
  eventually nonzero, the overlap-normalized state converges as `ε → 0`, and `i ε` times its
  coupling derivative at unit coupling tends to zero, then the limit is an eigenvector of
  `H₀ + W`. The coupling `g` enters through the time `log g / ε` at which the ramp
  `exp (ε t)` reaches `g`.

Proof sketch. Existence reuses the incoming propagator of `GellMannLowIncomingPropagator`
(Picard–Lindelöf on compact intervals, Grönwall in the time variable `exp (ε t)`, limit
`t₀ → -∞`). Propagators with different horizons agree, which yields one propagator on the whole
line. The interaction picture uses `W_I(t) = exp (i H₀ t) W exp (-i H₀ t)`, with
`‖W_I(t)‖ ≤ ‖W‖` because the free evolution is unitary. Uniqueness: the difference of two
solutions, viewed in the interaction picture, has norm `Y` with `Y' ≤ ‖W‖ exp (ε t) Y`.
Grönwall from time `a` gives `Y(t) ≤ Y(a) exp (‖W‖ exp (ε t) / ε)`, and `Y(a) → 0` as `a → -∞`.
`W` need not be self-adjoint.

Not covered:
- infinite-dimensional or unbounded Hamiltonians and field-theoretic versions;
- existence of the `ε → 0` limit in general: the nonzero overlap, the convergence of the
  normalized state and the decay of `ε ∂_g` of the normalized state stay hypotheses of the
  endpoint corollary;
- identification of the limit with the interacting ground state, and of the state with the
  perturbation series.

Catalogue: QF-31, using QF-85.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

open CoelestisShared.GellMannLowFreeEvolution

section AbstractGlobal

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- **Global incoming propagator.** A continuous generator with `‖A t‖ ≤ M exp (ε t)` for all
real `t` has an incoming propagator `U(t, -∞)` on the whole line. It solves `U' = A U` and obeys
the Dyson-series bound `‖U(t, -∞) - 1‖ ≤ exp (M exp (ε t) / ε) - 1`. -/
theorem globalIncomingPropagator_exists (A : ℝ → B) (hA : Continuous A) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hBound : ∀ t, ‖A t‖ ≤ M * Real.exp (ε * t)) :
    ∃ Uin : ℝ → B, (∀ t, HasDerivAt Uin (A t * Uin t) t) ∧
      ∀ t, ‖Uin t - 1‖ ≤ Real.exp (M / ε * Real.exp (ε * t)) - 1 := by
  sorry

end AbstractGlobal

section Concrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The interaction-picture map `exp (i (H₀ - E₀) t) = exp (-i E₀ t) exp (i H₀ t)`. -/
noncomputable def referenceFrame (H₀ : E →L[ℂ] E) (E₀ t : ℝ) : E →L[ℂ] E :=
  Complex.exp (-((t : ℂ) * ((E₀ : ℂ) * Complex.I))) • freeEvolution H₀ t

/-- `ψ` is the incoming switched state with rate `ε`: it is differentiable, solves
`i ψ' = H₀ ψ + exp (ε t) W ψ - E₀ ψ` for every real `t` (the Schrödinger equation of
`H₀ + exp (ε t) W` in the frame with the reference energy `E₀` subtracted), and its
interaction-picture form `exp (i (H₀ - E₀) t) ψ(t)` tends to `Φ₀` as `t → -∞`. -/
def IsIncomingSwitchedState (H₀ W : E →L[ℂ] E) (E₀ : ℝ) (Φ₀ : E) (ε : ℝ) (ψ : ℝ → E) :
    Prop :=
  Differentiable ℝ ψ ∧
    (∀ t, Complex.I • deriv ψ t =
      H₀ (ψ t) + ((Real.exp (ε * t) : ℝ) : ℂ) • W (ψ t) - (E₀ : ℂ) • ψ t) ∧
    Tendsto (fun t => referenceFrame H₀ E₀ t (ψ t)) atBot (𝓝 Φ₀)

/-- **Existence of the incoming switched state**, with the Dyson-series rate
`‖exp (i (H₀ - E₀) t) ψ(t) - Φ₀‖ ≤ (exp (‖W‖ exp (ε t) / ε) - 1) ‖Φ₀‖`. -/
theorem incomingSwitchedState_exists [Nontrivial E] (H₀ W : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (Φ₀ : E) (E₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → E, IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ ∧
      ∀ t, ‖referenceFrame H₀ E₀ t (ψ t) - Φ₀‖ ≤
        (Real.exp (‖W‖ / ε * Real.exp (ε * t)) - 1) * ‖Φ₀‖ := by
  sorry

/-- **Uniqueness of the incoming switched state.** Two incoming states with the same rate,
reference vector and energy coincide. `W` need not be self-adjoint. -/
theorem incomingSwitchedState_unique (H₀ W : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (Φ₀ : E) (E₀ : ℝ) {ε : ℝ} (hε : 0 < ε) {ψ₁ ψ₂ : ℝ → E}
    (h₁ : IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ₁)
    (h₂ : IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ₂) : ψ₁ = ψ₂ := by
  sorry

/-- **Existence and uniqueness** of the incoming switched state. -/
theorem incomingSwitchedState_existsUnique [Nontrivial E] (H₀ W : E →L[ℂ] E)
    (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃! ψ : ℝ → E, IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ := by
  sorry

/-- **Gell-Mann–Low endpoint from the incoming switched states (QF-85).** For each rate
`ε > 0` let `ψ ε` be the incoming switched state. Coupling `g` is reached at time `log g / ε`,
so unit coupling is time `0`. If the overlap `⟨Φ₀, ψ ε 0⟩` is eventually nonzero, the
overlap-normalized state converges to `χ` as `ε → 0⁺`, and `i ε` times its coupling derivative
at `g = 1` tends to zero, then `χ` is an eigenvector of `H₀ + W` with unit overlap. -/
theorem incomingSwitchedState_endpoint_eigenvector (H₀ W : E →L[ℂ] E) (E₀ : ℝ) (Φ₀ : E)
    (ψ : ℝ → ℝ → E) (hψ : ∀ ε, 0 < ε → IsIncomingSwitchedState H₀ W E₀ Φ₀ ε (ψ ε))
    (χ : E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪Φ₀, ψ ε 0⟫_ℂ ≠ 0)
    (hLimit : Tendsto (fun ε => (⟪Φ₀, ψ ε 0⟫_ℂ)⁻¹ • ψ ε 0) (𝓝[>] (0 : ℝ)) (𝓝 χ))
    (hShape : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) •
        deriv (fun g => (⟪Φ₀, ψ ε (Real.log g / ε)⟫_ℂ)⁻¹ • ψ ε (Real.log g / ε)) 1)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ⟪Φ₀, χ⟫_ℂ = 1 ∧ χ ≠ 0 ∧ (H₀ + W) χ = ⟪Φ₀, (H₀ + W) χ⟫_ℂ • χ := by
  sorry

end Concrete

end Coelestis.QuantumFieldTheory
