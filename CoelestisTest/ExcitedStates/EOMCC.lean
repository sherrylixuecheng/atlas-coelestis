import Coelestis.ExcitedStates.EOMCC

/-!
# Tests for ES-02 · EOM-CC as an eigenproblem of the similarity-transformed Hamiltonian

The example is `H = σ_z = [[1, 0], [0, −1]]`, `T = [[0, 1], [0, 0]]`, for which
`H̄ = e^{−T} H e^{T} = [[1, 2], [0, −1]]`.

1. **The hypotheses can hold together**: the biorthogonality theorem's hypotheses (a left
   eigenvector, a right eigenvector, distinct eigenvalues) are met by `H̄` with `L = (0, 1)`
   (eigenvalue `−1`) and `R = (1, 0)` (eigenvalue `1`); the right-eigenvector correspondence has
   a nonzero instance `R = (1, −1)`, eigenvalue `−1`.
2. **Known answer**: the pairing `L · R` of that pair is `0`, the left eigenvector
   `L' = (1, 1)` of eigenvalue `1` pairs to `1` with `R = (1, 0)` (pairing of equal eigenvalues
   need not vanish), and `H̄` is upper triangular but not symmetric (entry `(0, 1)` is `2`,
   entry `(1, 0)` is `0`).
3. **Known answer**: `H̄` has the same spectrum as `σ_z`.
-/

namespace Coelestis.ExcitedStates.EOMCCTest

open Matrix NormedSpace FQChem.VariationalMethods Coelestis.ExcitedStates

private abbrev Hbar : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, -1]

private theorem hbar_eq : transformed eomccExampleH eomccExampleT = Hbar :=
  eomccExample_transformed

/-- Test 1: `L = (0, 1)` is a left eigenvector of `H̄` with eigenvalue `−1`. -/
private theorem left_eig : ![0, 1] ᵥ* transformed eomccExampleH eomccExampleT =
    (-1 : ℂ) • ![0, 1] := by
  rw [hbar_eq]; ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]

/-- Test 1: `R = (1, 0)` is a right eigenvector of `H̄` with eigenvalue `1`. -/
private theorem right_eig : transformed eomccExampleH eomccExampleT *ᵥ ![1, 0] =
    (1 : ℂ) • ![1, 0] := by
  rw [hbar_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Tests 1 and 2: the biorthogonality hypotheses hold together, and the pairing is `0`. -/
example : (![0, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 0 :=
  eomcc_biorthogonal eomccExampleH eomccExampleT ![0, 1] ![1, 0] (-1) 1 left_eig right_eig
    (by norm_num)

/-- Test 2: the same pairing computed directly. -/
example : (![0, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 0 := by simp [dotProduct, Fin.sum_univ_two]

/-- Test 2: `L' = (1, 1)` is a left eigenvector with eigenvalue `1`, and pairs to `1` with
`R = (1, 0)` of the same eigenvalue. -/
example : ![1, 1] ᵥ* transformed eomccExampleH eomccExampleT = (1 : ℂ) • ![1, 1] ∧
    (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 1 := by
  rw [hbar_eq]
  refine ⟨?_, by simp [dotProduct, Fin.sum_univ_two]⟩
  ext i; fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two]

/-- Test 1: `R = (1, −1)` is a nonzero right eigenvector of `H̄` with eigenvalue `−1`, so
`e^{T} R` is a nonzero right eigenvector of `σ_z` with eigenvalue `−1`. -/
example : exp eomccExampleT *ᵥ ![1, -1] ≠ 0 ∧
    eomccExampleH *ᵥ (exp eomccExampleT *ᵥ ![1, -1]) =
      (-1 : ℂ) • (exp eomccExampleT *ᵥ ![1, -1]) := by
  refine (eomcc_right_eigenvector eomccExampleH eomccExampleT ![1, -1] (-1)).mp ⟨?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · rw [hbar_eq]; ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- Test 2: the entries `(0, 1)` and `(1, 0)` of `H̄` are `2` and `0`. -/
example : transformed eomccExampleH eomccExampleT 0 1 = 2 ∧
    transformed eomccExampleH eomccExampleT 1 0 = 0 := by
  rw [hbar_eq]; simp

/-- Test 3: `H̄` and `σ_z` have the same spectrum. -/
example : spectrum ℂ Hbar = spectrum ℂ eomccExampleH := by
  rw [← hbar_eq, eomcc_spectrum]

end Coelestis.ExcitedStates.EOMCCTest
