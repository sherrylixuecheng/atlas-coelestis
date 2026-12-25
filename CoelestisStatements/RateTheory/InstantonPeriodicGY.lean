import CoelestisStatements.RateTheory.InstantonPrimedDeterminant
import CoelestisShared.RateTheory.PeriodicJacobi

/-!
# Periodic Gel'fand–Yaglom: the cyclic fluctuation matrix and the monodromy (RT-13)

Theory. For the ring polymer (periodic imaginary time, `n` beads) the fluctuation matrix of
`−m d²/dτ² + W` is the cyclic Jacobi matrix: diagonal `2m/Δτ² + W(τ_k)`, off-diagonal
`−m/Δτ²` including the two corner entries. Its determinant is the periodic Gel'fand–Yaglom
formula: `(Δτ²/m)ⁿ det = tr(T_n ⋯ T_1) − 2`, where `T_j = [[2 + (Δτ²/m) W(jΔτ), −1], [1, 0]]`
is the one-step transfer matrix of the Störmer scheme, i.e. the discrete monodromy. If the
periodic matrix has an exact zero mode, the primed determinant is the `ε`-derivative of
`tr − 2` for `W + ε`.

Setting and assumptions (explicit hypotheses): `n = k + 3 ≥ 3` beads (so that the corner
entries do not coincide with the off-diagonal ones), `m ≠ 0`, `Δτ ≠ 0`, `W : ℝ → ℝ` arbitrary,
beads at `τ_k = (k + 1)Δτ`.

Contents.
* `cyclicTridiag_det`: corner expansion, `det C_n = det T_n − b² det T'_{n−2} − 2(−b)ⁿ`, with
  `T'` the tridiagonal block of the diagonal entries `d 1, …, d (n − 2)`.
* `stormer`: the Störmer scheme with arbitrary initial data `(Y₀, Y₁)`; `stormer_linear`
  (linearity in the data), `gyScheme_eq_stormer`, `stormer_shift` (the data `(1, 0)` give the
  Dirichlet scheme of the shifted potential).
* `transferProd_eq`: the product of transfer matrices has columns the two fundamental schemes.
* `periodic_gelfand_yaglom_discrete`: `(Δτ²/m)ⁿ det = tr(T_n ⋯ T_1) − 2`;
  `periodic_det_fundamental`: the same as `u_n + (v_{n+1} − v_n) − 2` with `u, v` the schemes
  for the data `(1, 1)` and `(0, 1)`.
* `periodicJacobi_isHermitian`, `periodicJacobi_add_const` (`W + ε` adds `ε·1`) and
  `periodic_primedDet_eq_limit`: with an exact zero mode,
  `(m/Δτ²)ⁿ (tr M_ε − 2)/ε → det'` as `ε → 0`.

Not covered: the continuum limit (in `InstantonPeriodicGYLimit`); non-constant shifts.

`cyclicTridiag`, `periodicJacobiMatrix` and `periodicJacobi_isHermitian` are defined and proved in
`CoelestisShared.RateTheory.PeriodicJacobi`, so that both trees share one copy of the proof that
appears in the statement of `periodic_primedDet_eq_limit`.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Case analysis on `Fin` index conditions. -/
local macro "fin_ifs" : tactic => `(tactic| (split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false, false_and, and_false] at *; omega) | (ring_nf; done) | (congr 1; omega) | (simp_all; done) | (exfalso; simp_all; omega) | (simp_all; ring_nf; done)))

/-- **Corner expansion** of the cyclic tridiagonal determinant (`n = k + 3`). -/
theorem cyclicTridiag_det (k : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (cyclicTridiag (k + 3) d b).det = (tridiag (k + 3) d b).det
      - b ^ 2 * (tridiag (k + 1) (fun i => d (i + 1)) b).det - 2 * (-b) ^ (k + 3) := by
  sorry

/-- The Störmer scheme for `m ÿ = W y` with initial data `Y₀`, `Y₁`. -/
noncomputable def stormer (Δ m : ℝ) (W : ℝ → ℝ) (Y₀ Y₁ : ℝ) : ℕ → ℝ
  | 0 => Y₀
  | 1 => Y₁
  | (j + 2) => 2 * stormer Δ m W Y₀ Y₁ (j + 1) - stormer Δ m W Y₀ Y₁ j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * stormer Δ m W Y₀ Y₁ (j + 1)

theorem stormer_succ_succ (Δ m : ℝ) (W : ℝ → ℝ) (Y₀ Y₁ : ℝ) (j : ℕ) :
    stormer Δ m W Y₀ Y₁ (j + 2) = 2 * stormer Δ m W Y₀ Y₁ (j + 1) - stormer Δ m W Y₀ Y₁ j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * stormer Δ m W Y₀ Y₁ (j + 1) := by
  sorry

/-- The scheme is linear in its initial data. -/
theorem stormer_linear (Δ m : ℝ) (W : ℝ → ℝ) (s a b a' b' : ℝ) (j : ℕ) :
    stormer Δ m W (s * a + a') (s * b + b') j =
      s * stormer Δ m W a b j + stormer Δ m W a' b' j := by
  sorry

/-- The Dirichlet scheme is `Δτ` times the scheme with data `(0, 1)`. -/
theorem gyScheme_eq_stormer (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    gyScheme Δ m W j = Δ * stormer Δ m W 0 1 j := by
  sorry

/-- The data `(1, 0)`: `−Δτ Y_{j+1}` is the Dirichlet scheme of the shifted potential
`W(· + Δτ)`. -/
theorem stormer_shift (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    -Δ * stormer Δ m W 1 0 (j + 1) = gyScheme Δ m (fun t => W (t + Δ)) j := by
  sorry

/-- The one-step transfer matrix `(Y_j, Y_{j−1}) ↦ (Y_{j+1}, Y_j)` of the Störmer scheme. -/
noncomputable def transferMatrix (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 + Δ ^ 2 / m * W (j * Δ), -1; 1, 0]

/-- The ordered product `T_j ⋯ T_1` (the discrete monodromy after `j` steps). -/
noncomputable def transferProd (Δ m : ℝ) (W : ℝ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | (j + 1) => transferMatrix Δ m W (j + 1) * transferProd Δ m W j

/-- The columns of the transfer product are the two fundamental schemes. -/
theorem transferProd_eq (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) :
    transferProd Δ m W j =
      !![stormer Δ m W 0 1 (j + 1), stormer Δ m W 1 0 (j + 1);
        stormer Δ m W 0 1 j, stormer Δ m W 1 0 j] := by
  sorry

/-- **Periodic Gel'fand–Yaglom identity (discrete).** For `n = k + 3` beads,
`(Δτ²/m)ⁿ det C_n = tr(T_n ⋯ T_1) − 2`. -/
theorem periodic_gelfand_yaglom_discrete (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0)
    (k : ℕ) :
    (Δ ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m Δ W).det =
      (transferProd Δ m W (k + 3)).trace - 2 := by
  sorry

/-- The periodic determinant through the fundamental schemes `u` (data `(1, 1)`) and `v` (data
`(0, 1)`): `(Δτ²/m)ⁿ det C_n = u_n + (v_{n+1} − v_n) − 2`, the discrete form of
`u(L) + v̇(L) − 2 = tr M(L) − 2`. -/
theorem periodic_det_fundamental (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ) :
    (Δ ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m Δ W).det =
      stormer Δ m W 1 1 (k + 3) +
        (stormer Δ m W 0 1 (k + 4) - stormer Δ m W 0 1 (k + 3)) - 2 := by
  sorry

/-- A constant shift of the potential shifts the matrix by a multiple of the identity. -/
theorem periodicJacobi_add_const (n : ℕ) (m Δ ε : ℝ) (W : ℝ → ℝ) :
    periodicJacobiMatrix n m Δ (fun t => W t + ε) =
      periodicJacobiMatrix n m Δ W + ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  sorry

/-- **Primed determinant from the monodromy.** If the periodic fluctuation matrix has an exact
zero mode `i₀`, then `(m/Δτ²)ⁿ (tr M_ε − 2)/ε → det'`, where `M_ε` is the transfer product for
the potential `W + ε`. -/
theorem periodic_primedDet_eq_limit (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ)
    (i₀ : Fin (k + 3))
    (hZero : (periodicJacobi_isHermitian (k + 3) m Δ W).eigenvalues i₀ = 0) :
    Tendsto (fun ε : ℝ => (m / Δ ^ 2) ^ (k + 3) *
        ((transferProd Δ m (fun t => W t + ε) (k + 3)).trace - 2) / ε) (𝓝[≠] 0)
      (𝓝 (primedDet (periodicJacobi_isHermitian (k + 3) m Δ W) i₀)) := by
  sorry

end Coelestis.RateTheory
