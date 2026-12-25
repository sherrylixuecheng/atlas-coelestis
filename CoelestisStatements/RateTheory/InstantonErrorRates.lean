import CoelestisStatements.RateTheory.InstantonPeriodicGYLimit

/-!
# Error rates for the Gel'fand–Yaglom limits (RT-13)

Theory. When the potential `W` of the Jacobi equation `m ÿ = W y` is Lipschitz on `[0, 2L]`,
the Störmer scheme converges at first order in the bead spacing `Δτ`: both the value `Y_{N+1}`
and the difference quotient `(Y_{N+2} − Y_{N+1})/Δτ` are within `C Δτ` of `y(L)` and `ẏ(L)`.
Consequently the Dirichlet determinant ratio is within `C/(N + 1)` of `y(L)/L`, and the
normalised periodic determinant within `C Δτ` of `tr M(L) − 2`.

Setting and assumptions (explicit hypotheses): `m > 0`, `L > 0`, `W` continuous and Lipschitz
with constant `ℓ` on `[0, 2L]`; the solutions are given functions with `HasDerivAt` hypotheses
on `ℝ`. The constants `C` are produced by the proofs from bounds on `W`, `y`, `ẏ` over
`[0, 2L]` (stated existentially; they do not depend on `N`).

Contents.
* `stormer_rate`: `|Y_{N+1} − y(L)| ≤ C Δτ` and `|(Y_{N+2} − Y_{N+1})/Δτ − ẏ(L)| ≤ C Δτ`.
* `gelfand_yaglom_rate`: `|det J_N / det J_N⁰ − y(L)/L| ≤ C/(N + 1)`.
* `periodic_gelfand_yaglom_rate`: `|(Δτ²/m)ⁿ det C_n − (tr M(L) − 2)| ≤ C Δτ`, `Δτ = L/n`.

Not covered here: second-order rates. The `O(Δτ²)` Gel'fand–Yaglom rates for `W ∈ C²` are in
`InstantonSecondOrderRate`, and the relative error `O(ħ)` of the one-dimensional Laplace
asymptotics is in `InstantonLaplaceError`.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- **First-order rate of the Störmer scheme** with data `(y(0), y(0) + Δτ ẏ(0))`,
`Δτ = L/(N + 1)`, for Lipschitz `W`. -/
theorem stormer_rate (m L ℓ : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) - y L| ≤
          C * (L / (N + 1)) ∧
        |(stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
            stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)) -
            y' L| ≤ C * (L / (N + 1)) := by
  sorry

/-- **Rate for the Dirichlet Gel'fand–Yaglom limit**: `|det J_N / det J_N⁰ − y(L)/L| ≤ C/(N+1)`
for Lipschitz `W`. -/
theorem gelfand_yaglom_rate (m L ℓ : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(jacobiMatrix N m (L / (N + 1)) W).det / (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det -
        y L / L| ≤ C / (N + 1) := by
  sorry

/-- **Rate for the periodic Gel'fand–Yaglom limit**: with `n = N + 3` and `Δτ = L/n`,
`|(Δτ²/m)ⁿ det C_n − (tr M(L) − 2)| ≤ C Δτ` for Lipschitz `W`. -/
theorem periodic_gelfand_yaglom_rate (m L ℓ : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (hW : Continuous W) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t) (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |((L / (N + 3)) ^ 2 / m) ^ (N + 3) * (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det -
        ((monodromy u u' v v' L).trace - 2)| ≤ C * (L / (N + 3)) := by
  sorry

end Coelestis.RateTheory
