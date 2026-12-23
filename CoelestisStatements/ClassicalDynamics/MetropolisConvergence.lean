import FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo
import CRNT.Stochastic.ErgodicConvergence

/-!
# MD-27 · Convergence of the finite Metropolis chain to its target law

Setting: a finite nonempty state space `X`, a target weight `p : X → ℝ` with every
`p x > 0` (for Boltzmann sampling `p x = exp (-β E x)`), and a proposal matrix `q`
that is nonnegative, symmetric (`q x y = q y x`) and row-stochastic (`∑ y, q x y = 1`).
The transition probabilities are the Metropolis kernel `metropolis p q x y` of the vendored
fqchem module behind MD-05 (row convention: entry `(x, y)` is the probability of the step
`x → y`, rejected mass on the diagonal). `metropolisMatrix p q` is that kernel as a matrix and
`targetLaw p = p / ∑ p` is the normalized target. A distribution is a row vector `μ`, and the
distribution after `n` steps is `μ ᵥ* metropolisMatrix p q ^ n`.

Results:
* `metropolis_targetLaw_stationary`: the normalized target is stationary.
* `metropolis_l1_geometric`: if `δ ≤ q x y * min 1 (p y / p x)` for all `x, y`
  (diagonal included), the ℓ¹ distance to the target after `n` steps is at most
  `(1 - |X| δ) ^ n` times the initial distance, for every initial vector of total sum one.
* `metropolis_boltzmann_l1_geometric`: for Boltzmann weights with `β ≥ 0`, proposal entries at
  least `ε` and energy differences `E y - E x ≤ Δ`, the explicit floor
  `δ = ε * exp (-(β * Δ))` gives this rate.
* `metropolis_tendsto_targetLaw`: if every proposal entry, the diagonal included, is strictly
  positive, the `n`-step distribution converges entrywise to the target from every initial
  vector of total sum one. The limit is identified as the target itself.

Version: finite state space, symmetric proposal with all entries positive (one-step Doeblin
condition). Diagonal positivity matters: with `q x x = 0` a two-state chain with uniform target
is periodic and does not converge.

Convention bridge: fqchem's kernel is row-stochastic; the imported crnt-lean results (MD-26) are
column-stochastic. The proof applies them to the transpose, using
`μ ᵥ* M ^ n = (Mᵀ) ^ n *ᵥ μ`.

Proof sketch: off the diagonal `metropolis p q x y = q x y * min 1 (p y / p x)`; on the diagonal
the rejected mass is at least `q x x`. Hence every entry is at least `δ`, and the Doeblin
contraction `CRNT.pow_mulVec_l1_le_geometric` (MD-26.2) compares the chain started at `μ`
with the chain started at the stationary target (MD-05.2), which stays put.

Not covered: the general irreducible aperiodic theorem (proposals with zero entries, primitivity
only of a power), non-symmetric Metropolis–Hastings proposals, countable or continuous state
spaces, and mixing-time constants beyond the stated one-step Doeblin bound.

Catalogue id: corollary of MD-05 with MD-26. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open Filter Topology Matrix
open FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo (metropolis move rowSum stationary)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The finite Metropolis kernel as a row-stochastic matrix: entry `(x, y)` is the probability
of the step `x → y`. -/
noncomputable def metropolisMatrix (p : X → ℝ) (q : X → X → ℝ) : Matrix X X ℝ :=
  Matrix.of (metropolis p q)

/-- The normalized target law `p x / ∑ y, p y`. -/
noncomputable def targetLaw (p : X → ℝ) : X → ℝ := fun x => p x / ∑ y, p y

/-- The normalized target of a positive weight is a stationary row vector of the Metropolis
matrix. -/
theorem metropolis_targetLaw_stationary (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hSymm : ∀ x y, q x y = q y x) :
    targetLaw p ᵥ* metropolisMatrix p q = targetLaw p := by
  sorry

/-- **Doeblin rate.** If every proposal-times-acceptance weight is at least `δ`, the ℓ¹ distance
between the `n`-step distribution and the target contracts by `(1 - |X| δ) ^ n`. -/
theorem metropolis_l1_geometric [Nonempty X] (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hNonneg : ∀ x y, 0 ≤ q x y) (hSymm : ∀ x y, q x y = q y x)
    (hRows : ∀ x, ∑ y, q x y = 1) {δ : ℝ} (hδ : ∀ x y, δ ≤ q x y * min 1 (p y / p x))
    (μ : X → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) :
    ∑ x, |(μ ᵥ* metropolisMatrix p q ^ n) x - targetLaw p x|
      ≤ (1 - (Fintype.card X : ℝ) * δ) ^ n * ∑ x, |μ x - targetLaw p x| := by
  sorry

/-- **Convergence.** With a symmetric, row-stochastic proposal whose entries are all strictly
positive (the diagonal included) and a positive target weight, the Metropolis chain started
from any vector of total sum one converges entrywise to the normalized target. -/
theorem metropolis_tendsto_targetLaw [Nonempty X] (p : X → ℝ) (q : X → X → ℝ)
    (hPos : ∀ x, 0 < p x) (hProp : ∀ x y, 0 < q x y) (hSymm : ∀ x y, q x y = q y x)
    (hRows : ∀ x, ∑ y, q x y = 1) (μ : X → ℝ) (hμ : ∑ x, μ x = 1) :
    Tendsto (fun n => μ ᵥ* metropolisMatrix p q ^ n) atTop (𝓝 (targetLaw p)) := by
  sorry

/-- **Boltzmann rate with an explicit Doeblin floor.** For `p x = exp (-(β * E x))` with
`β ≥ 0`, proposal entries at least `ε`, and every energy rise `E y - E x` at most `Δ`,
the ℓ¹ distance to the Boltzmann law contracts by `(1 - |X| ε exp (-(β Δ))) ^ n`. -/
theorem metropolis_boltzmann_l1_geometric [Nonempty X] (E : X → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (q : X → X → ℝ) (hNonneg : ∀ x y, 0 ≤ q x y) (hSymm : ∀ x y, q x y = q y x)
    (hRows : ∀ x, ∑ y, q x y = 1) {ε Δ : ℝ} (hFloor : ∀ x y, ε ≤ q x y)
    (hGap : ∀ x y, E y - E x ≤ Δ) (μ : X → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) :
    ∑ x, |(μ ᵥ* metropolisMatrix (fun x => Real.exp (-(β * E x))) q ^ n) x
        - targetLaw (fun x => Real.exp (-(β * E x))) x|
      ≤ (1 - (Fintype.card X : ℝ) * (ε * Real.exp (-(β * Δ)))) ^ n
        * ∑ x, |μ x - targetLaw (fun x => Real.exp (-(β * E x))) x| := by
  sorry

end Coelestis.ClassicalDynamics
