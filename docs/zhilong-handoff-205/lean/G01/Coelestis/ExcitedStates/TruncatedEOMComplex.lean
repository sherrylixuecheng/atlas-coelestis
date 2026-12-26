import Coelestis.Correlation.TruncatedCCNonvariational
import Coelestis.ExcitedStates.EOMCC
import Mathlib.Analysis.Matrix.Hermitian

/-!
# ES-02 · Truncated EOM-CC can give complex excitation energies for a Hermitian Hamiltonian

For the Hermitian Hamiltonian and singles-only cluster operator of
`Coelestis.Correlation.TruncatedCCNonvariational`, which satisfy the projected amplitude
equations, the singles block of the similarity-transformed Hamiltonian has the nonreal eigenvalue
`3/2 + i/2`. In the full space this cannot happen: the transform is a similarity, and an
eigenvector of a truncated block whose space is invariant is an eigenvector of the full matrix,
so its eigenvalue is real. The truncation without invariance is what fails.

Proof idea: explicit `2 × 2` eigenvector `(1, -i)`; for the positive statement map the eigenvector
back by `exp T` and use that a Hermitian quadratic form is real.

Not covered: behaviour near a conical intersection of a molecular Hamiltonian.
Catalogue id ES-02.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Matrix FQChem.VariationalMethods NormedSpace Coelestis.Correlation

/-- The singles block of the transformed Hamiltonian of the example. -/
noncomputable def truncEOMBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  (transformed truncCCHamiltonian truncCCCluster).submatrix ![1, 2] ![1, 2]

/-- The singles block has a nonreal eigenvalue although the Hamiltonian is Hermitian. -/
theorem truncEOM_complex_eigenvalue :
    truncCCHamiltonian.IsHermitian ∧ (![1, -Complex.I] : Fin 2 → ℂ) ≠ 0 ∧
    truncEOMBlock *ᵥ ![1, -Complex.I] = (3 / 2 + Complex.I / 2) • ![1, -Complex.I] ∧
    (3 / 2 + Complex.I / 2 : ℂ).im ≠ 0 := by
  refine ⟨truncCCHamiltonian_isHermitian, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · rw [truncEOMBlock, truncCC_transformed]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      first
        | ring
        | linear_combination (0 : ℂ) * Complex.I_mul_I
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  · have h : (3 / 2 + Complex.I / 2 : ℂ) =
        ((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    norm_num

/-- Eigenvalues of the full transformed Hamiltonian of a Hermitian matrix are real. -/
theorem transformed_eigenvalue_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H T : Matrix ι ι ℂ} (hH : H.IsHermitian) {R : ι → ℂ} {E : ℂ} (hR : R ≠ 0)
    (hEig : transformed H T *ᵥ R = E • R) : E.im = 0 := by
  obtain ⟨hw, hHw⟩ := (eomcc_right_eigenvector H T R E).mp ⟨hR, hEig⟩
  set w := exp T *ᵥ R with hwdef
  have him : (star w ⬝ᵥ (H *ᵥ w)).im = 0 := hH.im_star_dotProduct_mulVec_self w
  have hnorm : star w ⬝ᵥ w = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hpos : (∑ i, Complex.normSq (w i)) ≠ 0 := by
    intro hz
    apply hw
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (w i)).mp hz i
      (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp h
  rw [hHw, dotProduct_smul, smul_eq_mul, hnorm, Complex.im_mul_ofReal] at him
  exact (mul_eq_zero.mp him).resolve_right hpos

/-- If the truncated set `P` is invariant under the transformed Hamiltonian, eigenvalues of the
truncated problem (vectors supported on `P`) are real. -/
theorem truncated_eigenvalue_real_of_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H T : Matrix ι ι ℂ} (hH : H.IsHermitian) (P : Set ι)
    (hInv : ∀ i ∉ P, ∀ j ∈ P, transformed H T i j = 0) {R : ι → ℂ} {E : ℂ} (hR : R ≠ 0)
    (hSupp : ∀ i ∉ P, R i = 0)
    (hEig : ∀ i ∈ P, (transformed H T *ᵥ R) i = E * R i) : E.im = 0 := by
  refine transformed_eigenvalue_real hH hR (funext fun i => ?_)
  by_cases hi : i ∈ P
  · exact hEig i hi
  · rw [Pi.smul_apply, hSupp i hi, smul_zero]
    change ∑ j, transformed H T i j * R j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ P
    · rw [hInv i hi j hj, zero_mul]
    · rw [hSupp j hj, mul_zero]

end Coelestis.ExcitedStates
