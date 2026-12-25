import CoelestisStatements.RateTheory.InstantonPrimedLimit

/-!
# Second-order rates for the Gel'fand–Yaglom limits (RT-13)

Theory. For a fluctuation potential `W ∈ C²` the Störmer scheme `m (Y_{j+1} − 2Y_j + Y_{j−1}) =
Δτ² W(jΔτ) Y_j` started from exact samples `(y(0), y(Δτ))` has local truncation error
`O(Δτ⁴)` and global error `O(Δτ²)` (its discrete derivative `O(Δτ³)`). Consequently both
Gel'fand–Yaglom limits converge at rate `O(Δτ²)`:
* Dirichlet: `|det C_N(W)/det C_N(0) − y(L)/L| ≤ C Δτ²` for the solution with `y(0) = 0`,
  `ẏ(0) = 1`;
* periodic: `|(Δτ²/m)ⁿ det C_n(W) − (tr M(L) − 2)| ≤ C Δτ²` for an `L`-periodic `W`.
For the periodic limit the periodicity `W(τ + L) = W(τ)` is needed: without it the cyclic matrix
has a first-order error proportional to `W(L) − W(0)`. The proof uses the Floquet identity
`v(L + Δτ) = v(L) u(Δτ) + v̇(L) v(Δτ)`, which makes the comparison exact up to the discretisation
error.

Assumptions (explicit hypotheses): `m > 0`, `L > 0`; `W` twice differentiable with continuous
second derivative (`W₁`, `W₂`); the fundamental solutions given with `HasDerivAt` hypotheses.

Proof sketch: `sym_second_diff` and `fourth_order_local` (local truncation `≤ 2MΔτ⁴`, `M` a
bound on `(W y/m)''`); `taylor_second_bound`; `stormer_exact_start` (discrete Gronwall
`stab_uniform`); `periodic_shift_solution` (Floquet, from uniqueness via Gronwall); linearity of
the scheme to pass from exact-sample data to the data `(0, 1)`, `(1, 1)` of the determinant.

Rates are stated eventually in `N` (for all sufficiently fine meshes).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Mean-value bound on an interval in either orientation. -/
theorem abs_sub_le_of_deriv_le (F F' : ℝ → ℝ) (a x B : ℝ) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hB : ∀ s ∈ uIcc a (a + x), |F' s| ≤ B) : |F (a + x) - F a| ≤ B * |x| := by
  sorry

/-- Symmetric second difference: `|f(t + Δ) + f(t − Δ) − 2 f(t)| ≤ 2 M Δ²` if `|f''| ≤ M`. -/
theorem sym_second_diff (f f1 f2 : ℝ → ℝ) (t Δ M : ℝ) (hΔ : 0 ≤ Δ)
    (hf : ∀ s, HasDerivAt f (f1 s) s) (hf1 : ∀ s, HasDerivAt f1 (f2 s) s)
    (hM : ∀ s ∈ Icc (t - Δ) (t + Δ), |f2 s| ≤ M) :
    |f (t + Δ) + f (t - Δ) - 2 * f t| ≤ 2 * M * Δ ^ 2 := by
  sorry

/-- **Fourth-order local truncation error.** If `ÿ = g` and `|g''| ≤ M` on `[t − Δ, t + Δ]`,
`|y(t + Δ) − 2 y(t) + y(t − Δ) − Δ² g(t)| ≤ 2 M Δ⁴`. -/
theorem fourth_order_local (y y1 g g1 g2 : ℝ → ℝ) (t Δ M : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y1 s) s) (hy1 : ∀ s, HasDerivAt y1 (g s) s)
    (hg : ∀ s, HasDerivAt g (g1 s) s) (hg1 : ∀ s, HasDerivAt g1 (g2 s) s)
    (hM : ∀ s ∈ Icc (t - Δ) (t + Δ), |g2 s| ≤ M) :
    |y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t| ≤ 2 * M * Δ ^ 4 := by
  sorry

/-- Second-order Taylor bound: `|y(a + Δ) − y(a) − Δ ẏ(a) − Δ²/2 ÿ(a)| ≤ G Δ³` if `|y⃛| ≤ G`. -/
theorem taylor_second_bound (y y1 g g1 : ℝ → ℝ) (a Δ G : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y1 s) s) (hy1 : ∀ s, HasDerivAt y1 (g s) s)
    (hg : ∀ s, HasDerivAt g (g1 s) s) (hG : ∀ s ∈ Icc a (a + Δ), |g1 s| ≤ G) :
    |y (a + Δ) - y a - Δ * y1 a - Δ ^ 2 / 2 * g a| ≤ G * Δ ^ 3 := by
  sorry

/-- **Störmer scheme from exact samples**: with data `(y(0), y(Δ))`, error `O(N² M Δ⁴)` and
discrete-derivative error `O(N M Δ⁴)`. -/
theorem stormer_exact_start (m Δ : ℝ) (W y y1 g1 g2 : ℝ → ℝ) (N : ℕ) (Cw M E : ℝ) (hm : 0 < m)
    (hΔ : 0 ≤ Δ) (hCw : 0 ≤ Cw) (hM0 : 0 ≤ M)
    (hy : ∀ t, HasDerivAt y (y1 t) t) (hy1 : ∀ t, HasDerivAt y1 (W t * y t / m) t)
    (hg : ∀ t, HasDerivAt (fun t => W t * y t / m) (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hM : ∀ s ∈ Icc 0 ((N + 1) * Δ), |g2 s| ≤ M)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N →
      |(stormer Δ m W (y 0) (y Δ) (j + 1) - y ((j + 1 : ℕ) * Δ)) -
          (stormer Δ m W (y 0) (y Δ) j - y (j * Δ))| ≤ N * (2 * M * Δ ^ 4) * E ∧
      |stormer Δ m W (y 0) (y Δ) (j + 1) - y ((j + 1 : ℕ) * Δ)| ≤
        (N + 1) * (N * (2 * M * Δ ^ 4)) * E := by
  sorry

/-- The fourth-order data of a Jacobi solution: `(W y/m)'` and `(W y/m)''` for `W ∈ C²`. -/
theorem jacobi_g_derivs (m : ℝ) (W W1 W2 y y1 : ℝ → ℝ) (hm : 0 < m)
    (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hy : ∀ t, HasDerivAt y (y1 t) t) (hy1 : ∀ t, HasDerivAt y1 (W t * y t / m) t) :
    (∀ t, HasDerivAt (fun t => W t * y t / m) ((W1 t * y t + W t * y1 t) / m) t) ∧
      ∀ t, HasDerivAt (fun t => (W1 t * y t + W t * y1 t) / m)
        ((W2 t * y t + 2 * W1 t * y1 t + W t * (W t * y t / m)) / m) t := by
  sorry

/-- Bound of a continuous function on `[0, T]`, made nonnegative. -/
theorem exists_abs_bound_Icc (f : ℝ → ℝ) (T : ℝ) (hf : Continuous f) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, |f s| ≤ B := by
  sorry

/-- **Floquet shift.** For an `L`-periodic `W`, every solution satisfies
`y(L + T) = y(L) u(T) + ẏ(L) v(T)` (`T ≥ 0`). -/
theorem periodic_shift_solution (m L T : ℝ) (W y y' u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 ≤ T) (hWc : Continuous W) (hPer : ∀ t, W (t + L) = W t)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    y (L + T) = y L * u T + y' L * v T := by
  sorry

/-- `L/(N+1)` tends to zero. -/
theorem mesh_eventually_le (L δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, L / (N + c) ≤ δ := by
  sorry

/-- The zero solution of the scheme. -/
theorem stormer_zero_zero (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) : stormer Δ m W 0 0 j = 0 := by
  sorry

/-- **Second-order periodic Gel'fand–Yaglom rate.** For `W ∈ C²` with `W(τ + L) = W(τ)`,
`|(Δτ²/m)ⁿ det C_n − (tr M(L) − 2)| ≤ C Δτ²` for all sufficiently large `n = k + 3`. -/
theorem periodic_gelfand_yaglom_rate_sq (m L : ℝ) (W W1 W2 u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hW2 : Continuous W2) (hPer : ∀ t, W (t + L) = W t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |((L / (k + 3)) ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m (L / (k + 3)) W).det -
        ((monodromy u u' v v' L).trace - 2)| ≤ C * (L / (k + 3)) ^ 2 := by
  sorry

/-- **Second-order Dirichlet Gel'fand–Yaglom rate.** For `W ∈ C²` and the solution with
`y(0) = 0`, `ẏ(0) = 1`, `|det C_N(W)/det C_N(0) − y(L)/L| ≤ C Δτ²` for all large `N`. -/
theorem gelfand_yaglom_rate_sq (m L : ℝ) (W W1 W2 y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hW2 : Continuous W2) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |(jacobiMatrix N m (L / (N + 1)) W).det / (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det -
        y L / L| ≤ C * (L / (N + 1)) ^ 2 := by
  sorry

end Coelestis.RateTheory
