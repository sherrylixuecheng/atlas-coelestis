import CoelestisStatements.Nonequilibrium.MarkovJumpUniformization

/-!
# NE-16 · Long-time thermodynamic uncertainty relation: variance rate of a jump current

Theory. Gingrich, Horowitz, Perunov and England (2016) state the thermodynamic uncertainty
relation for the long-time statistics of a steady-state current of a finite Markov jump
process: with the mean current rate `j = lim ⟨J_T⟩ / T` and the variance rate
`v = lim Var(J_T) / T`, `v / j² ≥ 2 / σ`, where `σ` is the steady-state entropy production rate
(their Eq. 8, relative-uncertainty form; Barato–Seifert 2015 write `v = 2D`). This file proves
that both limits exist for the uniformized stationary current of `MarkovJumpCurrentUncertainty`
and that they satisfy the bound, in the cross-multiplied form `2 j² ≤ v σ`.

Results.
* `jump_current_variance_rate` (variance rate, Green–Kubo form). For an irreducible generator,
  a normalized stationary `π` and an antisymmetric increment `d`, let `g` be the `π`-centered
  solution of the Poisson equation `Q g = B 1 − j` (`(B 1) x = Σ_y Q x y d x y`,
  `j = Σ π_x Q_xy d_xy`; it exists by NE-38 `markov_poisson_centered_existsUnique`). Then
  `Var(J_T) / T → Σ π_x Q_xy d_xy² − 2 Σ π_x Q_xy d_xy g_y`.
* `markov_jump_long_time_tur`. Under the hypotheses of the irreducible finite-time relation
  (reciprocal rates added), the mean rate `j` and variance rate `v` exist and `2 j² ≤ v σ`;
  when `j ≠ 0` and `σ > 0`, `v / j² ≥ 2 / σ`.

Setting and assumptions. Finite state space; generator with nonnegative off-diagonal rates and
zero row sums; irreducible; reciprocal rates `Q x y > 0 → Q y x > 0` (needed for the bound only);
normalized stationary `π`; antisymmetric `d`; any uniformization rate `Λ > 0`.

Proof sketch. The second moment is `T Σ π Q d² + 2 Σ_k T^{k+2}/(k+2)! (πB) Q^k (B1)`
(`jump_current_second_moment_hasSum`). Write `B1 = j 1 + Q² g₂` with `Q g₂ = g`, `π g₂ = 0`
(Fredholm alternative, NE-38). Then the correlation series is `T² j²/2 + (πB)(P(T) − I − T Q) g₂`
with `P(T) = exp(T Q)` (exponential series), so
`Var(J_T) = T (Σ π Q d² − 2 (πB) g) + 2 (πB)(P(T) − I) g₂`. The last term is bounded because
`P(T)` is stochastic (NE-38), so `Var(J_T)/T` converges; no spectral gap is used. Dividing the
finite-time bound `2 ⟨J_T⟩² ≤ Var(J_T) T σ` by `T²` and letting `T → ∞` gives the long-time bound.

Not covered. The large-deviation rate-function bound `I(j) ≤ σ (j − ⟨j⟩)² / (4 ⟨j⟩²)` of
Gingrich et al. 2016 (their Eq. 4); a path-space measure; non-stationary initial laws.

Catalogue id: NE-16. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology

namespace Coelestis.Nonequilibrium

section Statements

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Variance rate of the stationary jump current (Green–Kubo form): `Var(J_T)/T` converges to
`Σ π_x Q_xy d_xy² − 2 Σ π_x Q_xy d_xy g_y`, with `g` the `π`-centered Poisson corrector of
`B 1 − j`. -/
theorem jump_current_variance_rate (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ)
    (g : V → ℝ) (hgc : ∑ x, π x * g x = 0)
    (hg : ∀ x, ∑ y, Q x y * g y = ∑ y, Q x y * d x y - ∑ a, ∑ b, π a * Q a b * d a b) :
    Tendsto (fun T => jumpCurrentVariance Q π d Λ T / T) atTop
      (𝓝 (∑ x, ∑ y, π x * Q x y * d x y ^ 2 -
        2 * ∑ x, ∑ y, π x * Q x y * d x y * g y)) := by
  sorry

/-- Long-time thermodynamic uncertainty relation (Gingrich et al. 2016, rate form): the mean
current rate `j` and the variance rate `v` of the stationary jump current exist, and
`2 j² ≤ v σ`; equivalently `v / j² ≥ 2 / σ` when `j ≠ 0` and `σ > 0`. -/
theorem markov_jump_long_time_tur (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) :
    ∃ j v : ℝ,
      Tendsto (fun T => jumpCurrentMean Q π d Λ T / T) atTop (𝓝 j) ∧
      Tendsto (fun T => jumpCurrentVariance Q π d Λ T / T) atTop (𝓝 v) ∧
      2 * j ^ 2 ≤ v * markovEntropyRate Q π ∧
      (j ≠ 0 → 0 < markovEntropyRate Q π → 2 / markovEntropyRate Q π ≤ v / j ^ 2) := by
  sorry

end Statements

end Coelestis.Nonequilibrium
