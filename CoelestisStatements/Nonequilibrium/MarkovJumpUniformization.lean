import CoelestisStatements.Nonequilibrium.MarkovJumpCurrentUncertainty
import CoelestisStatements.Nonequilibrium.FiniteMarkovGenerator

/-!
# NE-16 · Uniformization reproduces the jump process: semigroup, counting statistics,
irreducible case

Theory. The NE-16 uncertainty relation (`MarkovJumpCurrentUncertainty`) represents the
stationary jump process by uniformization: a Poisson(`ΛT`) number of steps of `P = I + Q/Λ`.
This file checks that representation against the standard generator description of a finite
Markov jump process and removes one explicit hypothesis of the headline.

Results.
* `uniformized_semigroup_hasSum` (Jensen's uniformization identity). For every real matrix `Q`,
  `Λ > 0` and `T ≥ 0`, `Σ_n Poisson(ΛT){n} · P^n = exp(T Q)` entrywise. No generator property
  is used. So the uniformized state at time `T` has the transition matrix
  `markovSemigroup Q T` of NE-38.
* `uniformized_tilted_hasSum` (full counting statistics). For an antisymmetric increment `d`,
  every initial vector `π`, every `θ` and every terminal weight `g`, the Poisson mixture of the
  skeleton expectations of `e^{θ J} g(X)` equals `π · exp(T Q_θ) g`, where the tilted generator is
  `(Q_θ)_xy = Q_xy e^{θ d_xy}`. This is the generator (Feynman–Kac) formula for the joint law of
  the counting current and the final state of the jump process. The right side does not involve
  `Λ`, so the uniformized law of `(J_T, X_T)` is the same for every `Λ > 0`.
  `jump_current_mgf` is the case `g = 1`: `E[e^{θ J_T}] = π · exp(T Q_θ) 1`.
* `markov_jump_current_uncertainty_irreducible`. For an irreducible generator, the positivity
  hypothesis `hPos` of `markov_jump_current_uncertainty` follows from the other hypotheses.
  It uses the NE-38 results `markov_stationary_exists` and `markov_stationary_unique`.

Setting and assumptions. A finite state space; real matrices throughout; Poisson weights from
Mathlib's `poissonMeasure`.

Not covered. A process on càdlàg path space is not built. The identification with the jump
process is through its transition semigroup and its tilted semigroup. These are the textbook
generator characterizations; Mathlib has no path-space construction. Microscopic
reversibility (`hRev`) cannot be dropped. The test file gives a one-way ring that satisfies all
other hypotheses, where the conclusion fails.

Catalogue id: NE-16 (supplement to `MarkovJumpCurrentUncertainty`). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

namespace Coelestis.Nonequilibrium

/-- The tilted generator `(Q_θ)_xy = Q_xy e^{θ d_xy}` of the counting current with increments
`d`. With `d x x = 0` its diagonal is that of `Q`. -/
noncomputable def tiltedGenerator {V : Type*} (Q : Matrix V V ℝ) (d : V → V → ℝ) (θ : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun x y => Q x y * Real.exp (θ * d x y)

section Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jensen's uniformization identity: `Σ_n Poisson(ΛT){n} (I + Q/Λ)^n = exp(T Q)`, entrywise. -/
theorem uniformized_semigroup_hasSum (Q : Matrix V V ℝ) (Λ T : ℝ) (hΛ : 0 < Λ) (hT : 0 ≤ T)
    (i j : V) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        (uniformizedKernel Q Λ ^ n) i j) (markovSemigroup Q T i j) := by
  sorry

/-- Counting statistics: the uniformized joint law of `(J_T, X_T)` is given by the tilted
generator, `Σ_n Poisson(ΛT){n} E_n[e^{θ J} g(X_n)] = π · exp(T Q_θ) g`, for every `Λ > 0`. -/
theorem uniformized_tilted_hasSum (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) (θ : ℝ) (g : V → ℝ) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n
          (fun i s => Real.exp (θ * s) * g i))
      (π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ g)) := by
  sorry

/-- Moment generating function of the counting current: `E[e^{θ J_T}] = π · exp(T Q_θ) 1`,
whatever the uniformization rate `Λ > 0`. -/
theorem jump_current_mgf (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) (θ : ℝ) :
    jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s)) =
      π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ fun _ => 1) := by
  sorry

/-- The uncertainty relation for an irreducible generator: positivity of the stationary law is
derived, not assumed. -/
theorem markov_jump_current_uncertainty_irreducible (Q : Matrix V V ℝ) (π : V → ℝ)
    (d : V → V → ℝ) (Λ T : ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    2 * jumpCurrentMean Q π d Λ T ^ 2 ≤
      jumpCurrentVariance Q π d Λ T * (T * markovEntropyRate Q π) := by
  sorry

end Proofs

end Coelestis.Nonequilibrium
