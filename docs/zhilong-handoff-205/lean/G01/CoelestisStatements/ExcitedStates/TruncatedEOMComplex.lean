import CoelestisStatements.Correlation.TruncatedCCNonvariational
import CoelestisStatements.ExcitedStates.EOMCC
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
  sorry

/-- Eigenvalues of the full transformed Hamiltonian of a Hermitian matrix are real. -/
theorem transformed_eigenvalue_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H T : Matrix ι ι ℂ} (hH : H.IsHermitian) {R : ι → ℂ} {E : ℂ} (hR : R ≠ 0)
    (hEig : transformed H T *ᵥ R = E • R) : E.im = 0 := by
  sorry

/-- If the truncated set `P` is invariant under the transformed Hamiltonian, eigenvalues of the
truncated problem (vectors supported on `P`) are real. -/
theorem truncated_eigenvalue_real_of_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H T : Matrix ι ι ℂ} (hH : H.IsHermitian) (P : Set ι)
    (hInv : ∀ i ∉ P, ∀ j ∈ P, transformed H T i j = 0) {R : ι → ℂ} {E : ℂ} (hR : R ≠ 0)
    (hSupp : ∀ i ∉ P, R i = 0)
    (hEig : ∀ i ∈ P, (transformed H T *ᵥ R) i = E * R i) : E.im = 0 := by
  sorry

end Coelestis.ExcitedStates
