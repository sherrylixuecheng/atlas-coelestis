import CoelestisStatements.RateTheory.InstantonPeriodicGY

/-!
# Periodic Gel'fand–Yaglom: the continuum limit (RT-13)

Theory. For the periodic fluctuation operator `−m d²/dτ² + W` on a circle of length `L`, the
normalised determinant of the `n`-bead cyclic matrix tends to `tr M(L) − 2`, where
`M(L) = [[u(L), v(L)], [u̇(L), v̇(L)]]` is the monodromy of the Jacobi equation `m ÿ = W y`
built from the fundamental solutions `u` (`u(0) = 1`, `u̇(0) = 0`) and `v` (`v(0) = 0`,
`v̇(0) = 1`).

Setting and assumptions (explicit hypotheses): `m > 0`, `L > 0`, `W` continuous on `ℝ`; the
fundamental solutions are given functions with `HasDerivAt` hypotheses on `ℝ` (their existence
is proved in `InstantonJacobiExistence`). Beads `τ_k = (k + 1)Δτ`, `Δτ = L/n`, `n = N + 3`.

Contents.
* `discrete_stability_pair`: discrete Gronwall bound for a perturbed three-term recursion,
  for both the values and the increments of the error.
* `taylor_first_bound`: `|y(a + Δ) − y(a) − Δ ẏ(a)| ≤ G Δ²` when `|ÿ| ≤ G`.
* `stormer_error_bound`: quantitative error of the Störmer scheme with initial data
  `(y(0), y(0) + Δ ẏ(0))`, for the value at `L` and for the difference quotient at `L`.
* `tendsto_of_mesh_bound`: a mesh-plus-modulus bound gives convergence.
* `stormer_tendsto`: `Y_{N+1} → y(L)` and `(Y_{N+2} − Y_{N+1})/Δτ → ẏ(L)`, `Δτ = L/(N + 1)`.
* `periodic_gelfand_yaglom`: `(Δτ²/m)ⁿ det C_n → tr M(L) − 2`.

Not covered: the continuum primed determinant (the `ε`-derivative of `tr M_ε(L)`, which would
need differentiability of the solutions in a parameter); error rates.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Discrete Gronwall bound for the error of a perturbed three-term recursion: values and
increments. -/
theorem discrete_stability_pair (N : ℕ) (e c τ : ℕ → ℝ) (κ A B : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (he0 : e 0 = 0) (he1 : |e 1| ≤ A)
    (hc : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ κ) (hτ : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ B)
    (hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1)) :
    ∀ j, j ≤ N →
      |e (j + 1) - e j| ≤ (A + j * B) * (1 + (N + 1) * κ) ^ j ∧
      |e (j + 1)| ≤ (j + 1) * (A + j * B) * (1 + (N + 1) * κ) ^ j := by
  sorry

/-- First-order Taylor bound: `|y(a + Δ) − y(a) − Δ ẏ(a)| ≤ G Δ²` when `|ÿ| ≤ G` on
`[a, a + Δ]`. -/
theorem taylor_first_bound (y y' g : ℝ → ℝ) (a Δ G : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (g s) s)
    (hG : ∀ s ∈ Icc a (a + Δ), |g s| ≤ G) :
    |y (a + Δ) - y a - Δ * y' a| ≤ G * Δ ^ 2 := by
  sorry

/-- **Quantitative error of the Störmer scheme** with initial data `(y(0), y(0) + Δ ẏ(0))`,
`Δ = L/(N + 1)`: bounds for the value at `L` and for the difference quotient at `L`, in terms
of bounds `G` on `ÿ = W y/m`, `C_w` on `W`, and a modulus `ε'` of `ÿ` at scale `Δ`, all on
`[0, 2L]`. -/
theorem stormer_error_bound (m L : ℝ) (N : ℕ) (W y y' : ℝ → ℝ) (G Cw ε' : ℝ) (hm : 0 < m)
    (hL : 0 < L) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hG : ∀ s ∈ Icc 0 (2 * L), |W s * y s / m| ≤ G) (hCw : ∀ s ∈ Icc 0 (2 * L), |W s| ≤ Cw)
    (hε' : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |s - t| ≤ L / (N + 1) →
      |W s * y s / m - W t * y t / m| ≤ ε') (hε'0 : 0 ≤ ε') :
    |stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) - y L| ≤
        (L * G * Real.exp (2 * (Cw / m) * L ^ 2)) * (L / (N + 1)) +
          (2 * L ^ 2 * Real.exp (2 * (Cw / m) * L ^ 2)) * ε' ∧
      |(stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
          stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)) -
          y' L| ≤
        (G * Real.exp (2 * (Cw / m) * L ^ 2) + G) * (L / (N + 1)) +
          (2 * L * Real.exp (2 * (Cw / m) * L ^ 2)) * ε' := by
  sorry

/-- A bound by the mesh plus a modulus that can be made arbitrarily small gives convergence. -/
theorem tendsto_of_mesh_bound (F : ℕ → ℝ) (L a b : ℝ) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ ε' > 0, ∃ δ > 0, ∀ N : ℕ, L / (N + 1) < δ → |F N| ≤ a * (L / (N + 1)) + b * ε') :
    Tendsto F atTop (𝓝 0) := by
  sorry

/-- **Convergence of the Störmer scheme with general data**, value and difference quotient:
with `Δτ = L/(N + 1)` and data `(y(0), y(0) + Δτ ẏ(0))`, `Y_{N+1} → y(L)` and
`(Y_{N+2} − Y_{N+1})/Δτ → ẏ(L)`. -/
theorem stormer_tendsto (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) :
    Tendsto (fun N : ℕ => stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1))
        atTop (𝓝 (y L)) ∧
      Tendsto (fun N : ℕ =>
        (stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
          stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)))
        atTop (𝓝 (y' L)) := by
  sorry

/-- The monodromy matrix of the Jacobi equation over one period, from the fundamental
solutions `u` (`u(0) = 1`, `u̇(0) = 0`) and `v` (`v(0) = 0`, `v̇(0) = 1`). -/
def monodromy (u u' v v' : ℝ → ℝ) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u L, v L; u' L, v' L]

/-- **Periodic Gel'fand–Yaglom theorem (discretised operator).** With `n = N + 3` beads and
`Δτ = L/n`, the normalised determinant of the periodic fluctuation matrix of
`−m d²/dτ² + W` tends to `tr M(L) − 2`. -/
theorem periodic_gelfand_yaglom (m L : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t) (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det)) atTop
      (𝓝 ((monodromy u u' v v' L).trace - 2)) := by
  sorry

end Coelestis.RateTheory
