import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rayleigh–Ritz for finite Hermitian matrices

Expand the quadratic form in an orthonormal eigenbasis to bound it below by
the least eigenvalue times the squared norm. For a nonempty index type, a
normalized eigenvector attains the bound. Used by CR-01 and CR-02.
-/

namespace Coelestis.Correlation.MatrixRayleigh

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

private theorem inner_toEuclideanLin (c : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 c) (A.toEuclideanLin (WithLp.toLp 2 c)) = star c ⬝ᵥ (A *ᵥ c) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem toEuclideanLin_eigenvectorBasis (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  have h := congrFun (hA.mulVec_eigenvectorBasis i) j
  change _ = hA.eigenvalues i • (hA.eigenvectorBasis i) j at h
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  exact h

/-- The energy of `c` in the eigenbasis: `Re c†Ac = Σ_i λ_i |⟨e_i, c⟩|²` (FormalChem's
`inner_eq_sum_eigenvalues`, for an arbitrary finite index type). -/
private theorem re_inner_eq_sum (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (inner ℂ ψ (A.toEuclideanLin ψ)).re =
      ∑ i, hA.eigenvalues i * ‖inner ℂ (hA.eigenvectorBasis i) ψ‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner ψ (A.toEuclideanLin ψ), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsym : (A.toEuclideanLin).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [← hsym, toEuclideanLin_eigenvectorBasis hA, inner_smul_left,
    ← inner_conj_symm ψ (hA.eigenvectorBasis i)]
  change ((starRingEnd ℂ) _ * ((starRingEnd ℂ) (hA.eigenvalues i : ℂ) * _)).re = _
  rw [Complex.conj_ofReal, mul_left_comm, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
  simp [Complex.sq_norm]

private theorem iInf_eigenvalues_le (hA : A.IsHermitian) (i : ι) :
    (⨅ j, hA.eigenvalues j) ≤ hA.eigenvalues i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- **Matrix Rayleigh–Ritz bound**: `λ_min · c†c ≤ Re c†Ac`. -/
theorem matrix_rayleigh (hA : A.IsHermitian) (c : ι → ℂ) :
    (⨅ j, hA.eigenvalues j) * (star c ⬝ᵥ c).re ≤ (star c ⬝ᵥ (A *ᵥ c)).re := by
  have hnorm : (star c ⬝ᵥ c).re = ‖(WithLp.toLp 2 c : EuclideanSpace ℂ ι)‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [← inner_toEuclideanLin, re_inner_eq_sum hA, hnorm,
    ← hA.eigenvectorBasis.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (iInf_eigenvalues_le hA i) (sq_nonneg _)

theorem eigenvector_normalized (hA : A.IsHermitian) (i : ι) :
    star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have h := hA.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have h1 := h i i
  simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [dotProduct_comm]
  exact h1

theorem mulVec_eigenvector (hA : A.IsHermitian) (i : ι) :
    A *ᵥ (hA.eigenvectorBasis i).ofLp =
      (hA.eigenvalues i : ℂ) • (hA.eigenvectorBasis i).ofLp := by
  rw [hA.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- **The bound is attained** by a normalized eigenvector of the least eigenvalue. -/
theorem matrix_rayleigh_attained [Nonempty ι] (hA : A.IsHermitian) :
    ∃ c : ι → ℂ, star c ⬝ᵥ c = 1 ∧ A *ᵥ c = ((⨅ j, hA.eigenvalues j : ℝ) : ℂ) • c := by
  obtain ⟨i, hi⟩ := Finite.exists_min hA.eigenvalues
  have hmin : (⨅ j, hA.eigenvalues j) = hA.eigenvalues i :=
    le_antisymm (iInf_eigenvalues_le hA i) (le_ciInf hi)
  exact ⟨_, eigenvector_normalized hA i, by rw [hmin, mulVec_eigenvector]⟩

end Coelestis.Correlation.MatrixRayleigh
