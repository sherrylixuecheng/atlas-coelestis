import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# QA-03 · Wigner's theorem on symmetry transformations (statement)

**Theory.** Wigner (1931): a symmetry of a quantum system is a map of pure states that preserves
every transition probability `|⟨ψ, φ⟩|²`. Such a map need not be linear, and it is only defined
on states, that is up to a phase on each vector. Wigner's theorem says that every symmetry is,
up to these phases, given by a single operator `U` that is either **unitary** (linear and
inner-product preserving) or **antiunitary** (conjugate-linear, with `⟨U ψ, U φ⟩ = conj ⟨ψ, φ⟩`;
time reversal is the standard example). Conversely, every map of this form preserves transition
probabilities.

**Setting.** A finite-dimensional complex inner-product space `E` (any dimension, including `0`
and `1`). A symmetry is described in Bargmann's form, as a map `T : E → E` on vectors whose
values on unit vectors matter: for all unit vectors `x, y`, `‖⟨T x, T y⟩‖ = ‖⟨x, y⟩‖`
(equivalent to preserving `|⟨x, y⟩|²`). Nothing is assumed about `T` off the unit sphere, and
neither linearity, continuity, nor surjectivity of `T` is assumed; `T` may change the phase of
each vector independently. A unitary is a linear isometric equivalence `E ≃ₗᵢ[ℂ] E`, an
antiunitary a conjugate-linear isometric equivalence `E ≃ₗᵢ⋆[ℂ] E` (Mathlib).

**Results.**
* `wigner_theorem`: if `T` preserves all transition probabilities between unit vectors, there is
  a unitary or an antiunitary `U` and, for every unit vector `x`, a phase `θ` with
  `T x = e^{iθ} U x`.
* `transitionProbability_of_unitary`, `transitionProbability_of_antiunitary`: the converse for
  each kind of operator.
* `wigner_iff`: the two directions together.

**Not covered here.** Infinite-dimensional (separable) Hilbert spaces; the formulation on the
projective space of rays or on rank-one projections (here a symmetry is a map of unit vectors and
the phases are explicit); uniqueness of `U` up to a global phase, and the fact that in dimension
`≥ 2` it cannot be both unitary and antiunitary; real and quaternionic Hilbert spaces; continuous
symmetry groups and Bargmann's theory of projective representations; Kadison's and Uhlhorn's
variants (preservation of orthogonality only, or of mixed states).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/WignerTheorem.lean` under the same names.
-/

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Coelestis.AdvancedQuantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Wigner's theorem** (finite dimension): a map that preserves every transition probability
`|⟨x, y⟩|` between unit vectors is, up to a phase on each unit vector, a unitary or an
antiunitary operator. -/
theorem wigner_theorem [FiniteDimensional ℂ E] (T : E → E)
    (hT : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    (∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) ∨
    (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) := by
  sorry

/-- Converse, unitary case: a unitary up to phases preserves transition probabilities. -/
theorem transitionProbability_of_unitary (T : E → E) (U : E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  sorry

/-- Converse, antiunitary case: an antiunitary up to phases preserves transition
probabilities. -/
theorem transitionProbability_of_antiunitary (T : E → E) (U : E ≃ₗᵢ⋆[ℂ] E)
    (hU : ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  sorry

/-- Wigner's theorem as an equivalence (finite dimension). -/
theorem wigner_iff [FiniteDimensional ℂ E] (T : E → E) :
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ↔
    ((∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) ∨
     (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x)) := by
  sorry

end Coelestis.AdvancedQuantum
