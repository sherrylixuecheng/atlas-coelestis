import CoelestisStatements.RateTheory.InstantonDeterminant

/-!
# The primed determinant: removing a zero mode (RT-13)

Theory. The instanton prefactor uses the fluctuation determinant with the time-translation zero
mode removed, `det'`. In finite dimension (the ring polymer) the fluctuation operator is a real
symmetric matrix `A`; with eigenvalues `λ_i` the primed determinant with respect to the mode
`i₀` is `det' A = ∏_{i ≠ i₀} λ_i`.

Setting and assumptions: `A` a real symmetric (`IsHermitian`) matrix over a finite index type;
eigenvalues as in Mathlib's spectral theorem.

Contents.
* `symm_spectral`: `A = U diag(λ) Uᵀ` with `U Uᵀ = Uᵀ U = 1`.
* `det_eq_eigenvalue_mul_primedDet`: `det A = λ_{i₀} · det' A`.
* `det_add_smul_one`: `det(A + ε·1) = ∏ (λ_i + ε)`.
* `primedDet_eq_limit`: if `λ_{i₀} = 0` (an exact zero mode), `det(A + ε·1)/ε → det' A` as
  `ε → 0`, `ε ≠ 0` — the regularised definition of the primed determinant.
* `exists_eigenvalue_near`: for every vector `u` and number `ρ` there is an eigenvalue with
  `(λ_i − ρ)² ‖u‖² ≤ ‖A u − ρ u‖²` (residual bound for an approximate eigenvector);
  `exists_eigenvalue_near_rayleigh`: the same with `ρ` the Rayleigh quotient `⟨u, Au⟩/⟨u, u⟩`.
* `det_eq_small_eigenvalue_mul_primedDet`: if `‖A u‖ ≤ η ‖u‖` for some `u ≠ 0`, then
  `det A = λ · det'` for an eigenvalue `λ` with `|λ| ≤ η` — the factorisation of the
  fluctuation determinant into the near-zero translation mode and the primed determinant.

Not covered here: the periodic Gel'fand–Yaglom formula and its continuum limit (in
`InstantonPeriodicGY` and `InstantonPeriodicGYLimit`). Not covered: a proof that the sampled bounce's
translation vector has residual `‖A u‖/‖u‖ → 0`; the continuum primed determinant.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Spectral form of a real symmetric matrix with orthogonal `U`. -/
theorem symm_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ ∧
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 ∧
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  sorry

/-- The primed determinant: the product of the eigenvalues other than the mode `i₀`. -/
noncomputable def primedDet {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (i₀ : ι) : ℝ :=
  ∏ i ∈ Finset.univ.erase i₀, hA.eigenvalues i

/-- `det A = λ_{i₀} · det' A`. -/
theorem det_eq_eigenvalue_mul_primedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i₀ : ι) :
    A.det = hA.eigenvalues i₀ * primedDet hA i₀ := by
  sorry

/-- `det(A + ε·1) = ∏ (λ_i + ε)`. -/
theorem det_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (ε : ℝ) :
    (A + ε • (1 : Matrix ι ι ℝ)).det = ∏ i, (hA.eigenvalues i + ε) := by
  sorry

/-- **Regularised primed determinant.** If the mode `i₀` is an exact zero mode,
`det(A + ε·1)/ε → det' A` as `ε → 0`. -/
theorem primedDet_eq_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (i₀ : ι) (hZero : hA.eigenvalues i₀ = 0) :
    Tendsto (fun ε : ℝ => (A + ε • (1 : Matrix ι ι ℝ)).det / ε) (𝓝[≠] 0)
      (𝓝 (primedDet hA i₀)) := by
  sorry

/-- **Residual bound for an approximate eigenvector.** For every vector `u` and number `ρ`
some eigenvalue satisfies `(λ_i − ρ)² ‖u‖² ≤ ‖A u − ρ u‖²`. -/
theorem exists_eigenvalue_near {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) (ρ : ℝ) :
    ∃ i, (hA.eigenvalues i - ρ) ^ 2 * (u ⬝ᵥ u) ≤
      (A *ᵥ u - ρ • u) ⬝ᵥ (A *ᵥ u - ρ • u) := by
  sorry

/-- The residual bound with `ρ` the Rayleigh quotient `⟨u, A u⟩/⟨u, u⟩`. -/
theorem exists_eigenvalue_near_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) :
    ∃ i, (hA.eigenvalues i - (u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) ^ 2 * (u ⬝ᵥ u) ≤
      (A *ᵥ u - ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) • u) ⬝ᵥ
        (A *ᵥ u - ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) • u) := by
  sorry

/-- **Near-zero mode and primed determinant.** If `‖A u‖ ≤ η ‖u‖` for some `u ≠ 0`, the
determinant factorises as `det A = λ_{i} · det'_{i} A` with `|λ_i| ≤ η`. -/
theorem det_eq_small_eigenvalue_mul_primedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hu : u ≠ 0) (hSmall : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ η ^ 2 * (u ⬝ᵥ u)) :
    ∃ i, |hA.eigenvalues i| ≤ η ∧ A.det = hA.eigenvalues i * primedDet hA i := by
  sorry

end Coelestis.RateTheory
