import Coelestis.RateTheory.InstantonDeterminant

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
  have hUnit := (hA.eigenvectorUnitary).2
  have hStar : star (hA.eigenvectorUnitary : Matrix ι ι ℝ) =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  · rw [← hStar]; exact mem_unitaryGroup_iff.1 hUnit
  · rw [← hStar]; exact mem_unitaryGroup_iff'.1 hUnit

/-- The primed determinant: the product of the eigenvalues other than the mode `i₀`. -/
noncomputable def primedDet {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (i₀ : ι) : ℝ :=
  ∏ i ∈ Finset.univ.erase i₀, hA.eigenvalues i

/-- `det A = λ_{i₀} · det' A`. -/
theorem det_eq_eigenvalue_mul_primedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i₀ : ι) :
    A.det = hA.eigenvalues i₀ * primedDet hA i₀ := by
  rw [hA.det_eq_prod_eigenvalues, primedDet,
    Finset.mul_prod_erase Finset.univ (fun i => hA.eigenvalues i) (Finset.mem_univ i₀)]
  simp

/-- `det(A + ε·1) = ∏ (λ_i + ε)`. -/
theorem det_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (ε : ℝ) :
    (A + ε • (1 : Matrix ι ι ℝ)).det = ∏ i, (hA.eigenvalues i + ε) := by
  obtain ⟨hSpec, hUUt, hUtU⟩ := symm_spectral A hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hEq : A + ε • (1 : Matrix ι ι ℝ) = U * diagonal (fun i => hA.eigenvalues i + ε) * Uᵀ := by
    have hD : diagonal (fun i => hA.eigenvalues i + ε) =
        diagonal hA.eigenvalues + ε • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal, hij]
    rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUUt,
      ← hSpec]
  rw [hEq, det_mul, det_mul, det_diagonal]
  have hdet : U.det * Uᵀ.det = 1 := by rw [← det_mul, hUUt, det_one]
  calc U.det * (∏ i, (hA.eigenvalues i + ε)) * Uᵀ.det
      = (∏ i, (hA.eigenvalues i + ε)) * (U.det * Uᵀ.det) := by ring
    _ = ∏ i, (hA.eigenvalues i + ε) := by rw [hdet, mul_one]

/-- **Regularised primed determinant.** If the mode `i₀` is an exact zero mode,
`det(A + ε·1)/ε → det' A` as `ε → 0`. -/
theorem primedDet_eq_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (i₀ : ι) (hZero : hA.eigenvalues i₀ = 0) :
    Tendsto (fun ε : ℝ => (A + ε • (1 : Matrix ι ι ℝ)).det / ε) (𝓝[≠] 0)
      (𝓝 (primedDet hA i₀)) := by
  have hCont : Continuous fun ε : ℝ => ∏ i ∈ Finset.univ.erase i₀, (hA.eigenvalues i + ε) :=
    by fun_prop
  have hLim := (hCont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [add_zero] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  rw [det_add_smul_one A hA ε,
    ← Finset.mul_prod_erase Finset.univ (fun i => hA.eigenvalues i + ε) (Finset.mem_univ i₀),
    hZero, zero_add, mul_div_cancel_left₀ _ hε']

/-- **Residual bound for an approximate eigenvector.** For every vector `u` and number `ρ`
some eigenvalue satisfies `(λ_i − ρ)² ‖u‖² ≤ ‖A u − ρ u‖²`. -/
theorem exists_eigenvalue_near {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) (ρ : ℝ) :
    ∃ i, (hA.eigenvalues i - ρ) ^ 2 * (u ⬝ᵥ u) ≤
      (A *ᵥ u - ρ • u) ⬝ᵥ (A *ᵥ u - ρ • u) := by
  obtain ⟨hSpec, hUUt, hUtU⟩ := symm_spectral A hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set ev := hA.eigenvalues with hev
  set c : ι → ℝ := Uᵀ *ᵥ u with hc
  have hNorm : ∀ x : ι → ℝ, (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    intro x
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hUtU, one_mulVec]
  have hu : u = U *ᵥ c := by rw [hc, mulVec_mulVec, hUUt, one_mulVec]
  have hRes : A *ᵥ u - ρ • u = U *ᵥ (fun i => (ev i - ρ) * c i) := by
    have h1 : A *ᵥ u = U *ᵥ (fun i => ev i * c i) := by
      conv_lhs => rw [hSpec]
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      congr 1
      funext j
      rw [mulVec_diagonal]
    conv_lhs => rw [h1, hu]
    rw [← mulVec_smul, ← mulVec_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨i, -, hMin⟩ := Finset.exists_min_image Finset.univ (fun i => (ev i - ρ) ^ 2)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  rw [hRes, hNorm, hu, hNorm]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := hMin j (Finset.mem_univ j)
  have hcj : 0 ≤ c j * c j := mul_self_nonneg _
  calc (ev i - ρ) ^ 2 * (c j * c j) ≤ (ev j - ρ) ^ 2 * (c j * c j) :=
        mul_le_mul_of_nonneg_right this hcj
    _ = (ev j - ρ) * c j * ((ev j - ρ) * c j) := by ring

/-- The residual bound with `ρ` the Rayleigh quotient `⟨u, A u⟩/⟨u, u⟩`. -/
theorem exists_eigenvalue_near_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) :
    ∃ i, (hA.eigenvalues i - (u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) ^ 2 * (u ⬝ᵥ u) ≤
      (A *ᵥ u - ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) • u) ⬝ᵥ
        (A *ᵥ u - ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) • u) := by
  exact exists_eigenvalue_near A hA u ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u))

/-- **Near-zero mode and primed determinant.** If `‖A u‖ ≤ η ‖u‖` for some `u ≠ 0`, the
determinant factorises as `det A = λ_{i} · det'_{i} A` with `|λ_i| ≤ η`. -/
theorem det_eq_small_eigenvalue_mul_primedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hu : u ≠ 0) (hSmall : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ η ^ 2 * (u ⬝ᵥ u)) :
    ∃ i, |hA.eigenvalues i| ≤ η ∧ A.det = hA.eigenvalues i * primedDet hA i := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_near A hA u 0
  refine ⟨i, ?_, det_eq_eigenvalue_mul_primedDet A hA i⟩
  simp only [sub_zero, zero_smul] at hi
  have huu : 0 < u ⬝ᵥ u := by
    have h0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hu
      funext j
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).1 h.symm
      exact mul_self_eq_zero.1 (hsum j (Finset.mem_univ j))
  have hsq : hA.eigenvalues i ^ 2 ≤ η ^ 2 := by
    have := hi.trans hSmall
    exact le_of_mul_le_mul_right this huu
  exact abs_le_of_sq_le_sq' hsq hη |> fun h => abs_le.2 h

end Coelestis.RateTheory
