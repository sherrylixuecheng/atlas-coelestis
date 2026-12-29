import CoelestisStatements.Nonequilibrium.NetworkCurrentPathMoments
import CoelestisStatements.Nonequilibrium.StationaryNetworkScore
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# NE-16 · Thermodynamic uncertainty relation for stationary finite Markov jump processes

Theory. For a stationary finite Markov jump process and any antisymmetric current
`J_T = Σ_jumps d(x, y)` counted on `[0, T]`, the finite-time thermodynamic uncertainty relation
`Var(J_T) / ⟨J_T⟩² ≥ 2 / (T σ)` holds, where `σ` is the stationary entropy production rate
(Barato–Seifert 2015, conjecture; Gingrich–Horowitz–Perunov–England 2016, long-time proof;
Pietzonka–Ritort–Seifert 2017 and Horowitz–Gingrich 2017, finite time). Stated here in the
cross-multiplied form `2 ⟨J_T⟩² ≤ Var(J_T) · T σ`, which also covers a zero mean current.

Setting and assumptions. A finite state space `V`; a generator `Q` with nonnegative off-diagonal
rates and zero row sums; microscopic reversibility `Q x y > 0 → Q y x > 0`; a strictly positive
normalized stationary law `π` (`π Q = 0`); an antisymmetric increment `d` (`d y x = -d x y`).
Irreducibility is not assumed: any positive stationary law works.

Model of the process (uniformization). For a rate `Λ` at least every escape rate `-Q x x`, the
process started from `π` makes a Poisson(`ΛT`) number of steps of the stochastic matrix
`P = I + Q/Λ`, started from `π`; self-loops of `P` are fictitious jumps and carry no current
(`d x x = 0`). `jumpCurrentExpect Q π d Λ T f` is `E[f(J_T)]` in this representation, built from
the `n`-step path expectation `networkPathExpectation` (NE-41) and Mathlib's `poissonMeasure`.
`jump_current_mean_formula` and `jump_current_second_moment_hasSum` show that the first two
moments are `T Σ π_x Q_xy d_xy` and `T Σ π_x Q_xy d_xy² + 2 Σ_j T^(j+2)/(j+2)! (πB) Q^j (B 1)`
(`B x y = Q x y d x y`), so they do not depend on `Λ`; the uncertainty relation is therefore
stated for every `Λ > 0`.

Proof sketch. Exact `n`-step moments of a quadratic in the running sum (backward recursion). A
virtual perturbation `Q_xy (1 + θ F_xy)`, `F = (π_x Q_xy − π_y Q_yx)/(π_x Q_xy + π_y Q_yx)`, keeps
`π` stationary and scales the mean current by `1 + θ`; its uniformized score `ζ` has zero drift and
zero stationary inflow, so `0 ≤ E[(J − μ + tZ)²] = Var + 2tμ + t² ΛT E[ζ²]` for all `t`. The
discriminant gives `μ² ≤ Var · T (Σ π Q F² + R(Λ))`, with `2 Σ π Q F² ≤ σ` edge by edge (NE-43)
and a self-loop remainder `R(Λ) → 0` as `Λ → ∞`; the moments do not depend on `Λ`.

Not covered: non-stationary initial laws, continuous diffusions, the long-time (large deviation)
form, and a construction of the jump process as a measure on càdlàg paths (the uniformized
representation is the definition used here).

Catalogue id: NE-16. Written by Claude Opus 5.5 medium.
-/

-- ==== appended: R-NE16 (Claude Opus 5.5 medium, 2026-12-25) ====
set_option autoImplicit false
open scoped BigOperators NNReal Matrix
open Finset

namespace Coelestis.Nonequilibrium

/-- The uniformized one-step kernel `P = I + Q/Λ`. -/
noncomputable def uniformizedKernel {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (Λ : ℝ) : Matrix V V ℝ :=
  1 + Λ⁻¹ • Q

/-- Expectation of `f(J_T)` for the counting current with increments `d`. -/
noncomputable def jumpCurrentExpect {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
    networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n (fun _ s => f s)

/-- Mean of the counting current `J_T`. -/
noncomputable def jumpCurrentMean {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ) : ℝ :=
  jumpCurrentExpect Q π d Λ T id

/-- Variance of the counting current `J_T`. -/
noncomputable def jumpCurrentVariance {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ) : ℝ :=
  jumpCurrentExpect Q π d Λ T (fun s => s ^ 2) - jumpCurrentMean Q π d Λ T ^ 2

/-- Stationary entropy production rate `σ = Σ_{x≠y} π_x Q_xy log(π_x Q_xy / (π_y Q_yx))`. -/
noncomputable def markovEntropyRate {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else π x * Q x y * Real.log (π x * Q x y / (π y * Q y x))

/-- The flux matrix `B x y = Q x y * d x y`. -/
noncomputable def currentFlux {V : Type*} (Q : Matrix V V ℝ) (d : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun x y => Q x y * d x y

/-- The current correlation coefficient `(π B) Q^j (B 1)`. -/
noncomputable def currentCorrelation {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (j : ℕ) : ℝ :=
  Matrix.vecMul π (currentFlux Q d) ⬝ᵥ ((Q ^ j) *ᵥ (currentFlux Q d *ᵥ fun _ => 1))

section Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The uniformized mean current equals `T Σ π_x Q_xy d_xy`, whatever the rate `Λ`. -/
theorem jump_current_mean_formula (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hRow : ∀ x, ∑ y, Q x y = 0) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    jumpCurrentExpect Q π d Λ T id = T * ∑ x, ∑ y, π x * Q x y * d x y := by
  sorry

/-- The uniformized second moment, in a form free of `Λ`. -/
theorem jump_current_second_moment_hasSum (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (Λ T : ℝ) (hRow : ∀ x, ∑ y, Q x y = 0) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n (fun _ s => s ^ 2))
      (T * ∑ x, ∑ y, π x * Q x y * d x y ^ 2 +
        2 * ∑' j : ℕ, T ^ (j + 2) / (j + 2).factorial * currentCorrelation Q π d j) := by
  sorry

/-- The finite-time TUR for the stationary counting current (cross-multiplied form). -/
theorem markov_jump_current_uncertainty (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (Λ T : ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    2 * jumpCurrentMean Q π d Λ T ^ 2 ≤
      jumpCurrentVariance Q π d Λ T * (T * markovEntropyRate Q π) := by
  sorry

/-- Ratio form `Var(J_T)/⟨J_T⟩² ≥ 2/(T σ)`. -/
theorem markov_jump_current_uncertainty_ratio (Q : Matrix V V ℝ) (π : V → ℝ)
    (d : V → V → ℝ) (Λ T : ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) (hMean : jumpCurrentMean Q π d Λ T ≠ 0)
    (hσ : 0 < T * markovEntropyRate Q π) :
    2 / (T * markovEntropyRate Q π) ≤
      jumpCurrentVariance Q π d Λ T / jumpCurrentMean Q π d Λ T ^ 2 := by
  sorry

end Proofs

end Coelestis.Nonequilibrium
