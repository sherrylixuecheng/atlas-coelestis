import CoelestisStatements.RateTheory.InstantonContinuumLink
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fluctuation determinants: discrete Gel'fand–Yaglom and the collective coordinate (RT-13)

Theory. The prefactor of the instanton rate contains the determinant of the fluctuation
operator `−m d²/dτ² + W(τ)` with `W = V''(q(τ))`, normalised by the free operator `−m d²/dτ²`.
On `[0, L]` with Dirichlet ends it is computed by the Gel'fand–Yaglom method: the ratio equals
`y(L)/L`, where `y` solves the Jacobi equation `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`. The time
translation zero mode of the bounce is traded for a collective coordinate with Jacobian
`√(S₀/m)`, where `S₀ = m ∫ q̇²` is the bounce action.

Setting and assumptions (explicit hypotheses).
* Discretisation: `N` interior beads at `τ_k = (k + 1)Δτ`, `L = (N + 1)Δτ`; the Dirichlet
  fluctuation matrix `jacobiMatrix` is tridiagonal, diagonal `2m/Δτ² + W(τ_k)`, off-diagonal
  `−m/Δτ²`.
* Convergence: `m > 0`, `L > 0`, `W` continuous, `y` twice differentiable on `ℝ` with
  `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1` (the existence of `y` is a hypothesis).

Contents.
* `tridiag_det_succ_succ`: the three-term recursion for tridiagonal determinants (Laplace
  expansion and reversal).
* `discrete_gelfand_yaglom`: `Δτ (Δτ²/m)^N det J_N = Y_{N+1}`, where `Y` is the Störmer
  (central-difference) scheme for the Jacobi equation, `gyScheme`; `free_jacobi_det`:
  `det J_N⁰ = (N + 1)(m/Δτ²)^N`; `jacobi_det_ratio`: `det J_N / det J_N⁰ = Y_{N+1}/L`.
* `gyScheme_tendsto`: the scheme converges, `Y_{N+1} → y(L)` as `N → ∞` (consistency from a
  second-order Taylor bound with continuous `ÿ`, stability from a discrete Gronwall bound).
* `gelfand_yaglom`: `det J_N / det J_N⁰ → y(L)/L`.
* Collective coordinate: `bounce_velocity_sq_integral` (`m ∫_0^{2T} q̇² = S₀`, the bounce
  action), `bounce_translate_velocity_sq` (the same for every translate of the periodic
  bounce), `collective_coordinate_factor` (integrating the zero-mode Jacobian
  `√(m/2πħ)·‖∂_{τ₀} q(· + τ₀)‖` over the orbit gives `2T √(S₀/(2πħ))`), and
  `bounce_discrete_zero_mode_norm` (for the sampled ring, `Σ (x_{k+1} − x_k)²/Δτ → S₀/m`).

Not covered here: the primed determinant (in `InstantonPrimedDeterminant` and
`InstantonPeriodicGY`); the existence theorem for the Jacobi equation (in
`InstantonJacobiExistence`). Not covered: the full Faddeev–Popov change of variables in `ℝᴺ`
(collective plus transverse coordinates); error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory Matrix

namespace Coelestis.RateTheory

/-! ### Tridiagonal determinants -/

/-- The symmetric tridiagonal `n × n` matrix with diagonal `d 0, …, d (n − 1)` and constant
off-diagonal `b`. -/
def tridiag (n : ℕ) (d : ℕ → ℝ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = j then d i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then b else 0

/-- Expansion along the first column. -/
theorem tridiag_det_top (n : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (tridiag (n + 2) d b).det = d 0 * (tridiag (n + 1) (fun i => d (i + 1)) b).det -
      b ^ 2 * (tridiag n (fun i => d (i + 2)) b).det := by
  sorry

/-- Reversal: the determinant only depends on the diagonal read backwards or forwards. -/
theorem tridiag_det_rev (n : ℕ) (d d' : ℕ → ℝ) (b : ℝ)
    (hRev : ∀ i, i < n → d' i = d (n - 1 - i)) :
    (tridiag n d' b).det = (tridiag n d b).det := by
  sorry

/-- **Three-term recursion** for the leading blocks:
`det T_{n+2} = d(n + 1) det T_{n+1} − b² det T_n`. -/
theorem tridiag_det_succ_succ (n : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (tridiag (n + 2) d b).det =
      d (n + 1) * (tridiag (n + 1) d b).det - b ^ 2 * (tridiag n d b).det := by
  sorry

/-- The Dirichlet fluctuation matrix of `−m d²/dτ² + W` with `N` interior beads at
`τ_k = (k + 1)Δτ`. -/
noncomputable def jacobiMatrix (N : ℕ) (m Δ : ℝ) (W : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  tridiag N (fun k => 2 * m / Δ ^ 2 + W ((k + 1) * Δ)) (-(m / Δ ^ 2))

/-- The Störmer (central-difference) scheme for `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`:
`Y₀ = 0`, `Y₁ = Δ`, `Y_{j+2} = 2Y_{j+1} − Y_j + (Δ²/m) W((j + 1)Δ) Y_{j+1}`. -/
noncomputable def gyScheme (Δ m : ℝ) (W : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => Δ
  | (j + 2) => 2 * gyScheme Δ m W (j + 1) - gyScheme Δ m W j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * gyScheme Δ m W (j + 1)

/-- **Discrete Gel'fand–Yaglom identity.** The normalised determinant of the `N`-bead
fluctuation matrix is the `(N + 1)`-th step of the Störmer scheme for the Jacobi equation. -/
theorem discrete_gelfand_yaglom (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    Δ * (Δ ^ 2 / m) ^ N * (jacobiMatrix N m Δ W).det = gyScheme Δ m W (N + 1) := by
  sorry

theorem gyScheme_free (Δ m : ℝ) (j : ℕ) : gyScheme Δ m (fun _ => 0) j = j * Δ := by
  sorry

/-- The free Dirichlet determinant: `det J_N⁰ = (N + 1)(m/Δτ²)^N`. -/
theorem free_jacobi_det (m Δ : ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    (jacobiMatrix N m Δ (fun _ => 0)).det = (N + 1) * (m / Δ ^ 2) ^ N := by
  sorry

/-- **Gel'fand–Yaglom ratio at finite `N`.** With `L = (N + 1)Δτ`,
`det J_N / det J_N⁰ = Y_{N+1}/L`. -/
theorem jacobi_det_ratio (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    (jacobiMatrix N m Δ W).det / (jacobiMatrix N m Δ (fun _ => 0)).det =
      gyScheme Δ m W (N + 1) / ((N + 1) * Δ) := by
  sorry

/-- Discrete Gronwall bound for the error of a perturbed three-term recursion. -/
theorem discrete_stability (N : ℕ) (e c τ : ℕ → ℝ) (κ A B : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (he0 : e 0 = 0) (he1 : |e 1| ≤ A)
    (hc : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ κ) (hτ : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ B)
    (hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1)) :
    |e (N + 1)| ≤ (N + 1) * (A + N * B) * (1 + (N + 1) * κ) ^ N := by
  sorry

/-- Second-order Taylor bound for a central second difference. -/
theorem second_diff_bound (y y' g : ℝ → ℝ) (t Δ ε : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (g s) s)
    (hg : ∀ s ∈ Icc (t - Δ) (t + Δ), |g s - g t| ≤ ε) :
    |y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t| ≤ 2 * ε * Δ ^ 2 := by
  sorry

/-- **Convergence of the Störmer scheme** to the solution of `m ÿ = W y`, `y(0) = 0`,
`ẏ(0) = 1`: with `Δτ = L/(N + 1)`, `Y_{N+1} → y(L)`. -/
theorem gyScheme_tendsto (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    Tendsto (fun N : ℕ => gyScheme (L / (N + 1)) m W (N + 1)) atTop (𝓝 (y L)) := by
  sorry

/-- **Gel'fand–Yaglom theorem (discretised operator).** With `Δτ = L/(N + 1)`, the ratio of the
Dirichlet determinants of `−m d²/dτ² + W` and `−m d²/dτ²` on `N` beads tends to `y(L)/L`,
where `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`. -/
theorem gelfand_yaglom (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    Tendsto (fun N : ℕ => (jacobiMatrix N m (L / (N + 1)) W).det /
      (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y L / L)) := by
  sorry

/-- The zero-mode norm: `m ∫_0^{2T} q̇² = S₀ = 2 ∫_a^b √(2m(V − E))`, the bounce action. -/
theorem bounce_velocity_sq_integral (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    m * ∫ τ in (0 : ℝ)..2 * T, deriv q τ ^ 2 = 2 * wkbBarrierIntegral m E V a b := by
  sorry

/-- The zero-mode norm along the orbit: every translate of the periodically continued bounce
has `m ∫_0^{2T} q̇² = S₀`. -/
theorem bounce_translate_velocity_sq (m E a b T c : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    m * ∫ τ in (0 : ℝ)..2 * T,
      deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + c)) τ ^ 2 =
      2 * wkbBarrierIntegral m E V a b := by
  sorry

/-- **Collective-coordinate factor.** The Jacobian of the zero-mode amplitude with respect to
the collective coordinate `τ₀` is the norm `‖∂_{τ₀} q(· + τ₀)‖ = (∫_0^{2T} q̇²)^{1/2}`. Integrated
over the orbit `τ₀ ∈ [0, 2T]` with the Gaussian normalisation `√(m/2πħ)` it gives
`2T √(S₀/(2πħ))`, `S₀ = 2 ∫_a^b √(2m(V − E))`. -/
theorem collective_coordinate_factor (m E a b T ħ : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hħ : 0 < ħ) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    ∫ τ₀ in (0 : ℝ)..2 * T, Real.sqrt (m / (2 * Real.pi * ħ)) *
      Real.sqrt (∫ τ in (0 : ℝ)..2 * T,
        deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + τ₀)) τ ^ 2) =
      2 * T * Real.sqrt (2 * wkbBarrierIntegral m E V a b / (2 * Real.pi * ħ)) := by
  sorry

/-- **Discrete zero-mode norm.** For the ring of `N + 1` beads sampled from the bounce, the
generator of the cyclic shift, `u_k = x_{k+1} − x_k`, satisfies `Σ u_k²/Δτ → S₀/m`. -/
theorem bounce_discrete_zero_mode_norm (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    Tendsto (fun N : ℕ => ∑ k : Fin (N + 1),
      (sampledPath N (2 * T) q (k + 1) - sampledPath N (2 * T) q k) ^ 2 / (2 * T / (N + 1)))
      atTop (𝓝 (2 * wkbBarrierIntegral m E V a b / m)) := by
  sorry

end Coelestis.RateTheory
