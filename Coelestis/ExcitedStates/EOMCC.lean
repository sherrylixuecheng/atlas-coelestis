import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# ES-02 · EOM-CC as an eigenproblem of the similarity-transformed Hamiltonian (proof)

Proofs of the statements in `CoelestisStatements/ExcitedStates/EOMCC.lean`, under the same
names. Catalogue id ES-02.

**Proof sketch.** `e^{−T}` is the inverse of `e^{T}` (Mathlib `Matrix.exp_neg`, `isUnit_exp`;
fqchem `expClusterInverse`). The characteristic polynomial is invariant under cyclic
permutation (`Matrix.charpoly_mul_comm`), so `charpoly (e^{−T} H e^{T}) = charpoly (H e^{T} e^{−T})
= charpoly H`; the spectrum of a matrix is the set of roots of its characteristic polynomial.
Multiplying `H̄ R = E R` on the left by `e^{T}` gives `H (e^{T} R) = E (e^{T} R)`, and back by
`e^{−T}`; for left eigenvectors multiply on the right by `e^{−T}`. Invertibility of `e^{T}` keeps
vectors nonzero. Biorthogonality: `E₁ (L·R) = (L H̄)·R = L·(H̄ R) = E₂ (L·R)`. For the
counterexample `T = [[0, 1], [0, 0]]` has `T² = 0`, so `e^{±T} = 1 ± T` and
`H̄ = (1 − T) σ_z (1 + T) = [[1, 2], [0, −1]]`.
-/

namespace Coelestis.ExcitedStates

open Matrix NormedSpace FQChem.VariationalMethods

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exp_mul_exp_neg (T : Matrix ι ι ℂ) : exp T * exp (-T) = 1 := by
  simpa only [neg_neg] using expClusterInverse (-T)

/-- `e^{−T}` is the matrix inverse of `e^{T}` (Mathlib `Matrix.exp_neg`), and `e^{T}` is
invertible (`Matrix.isUnit_exp`). -/
theorem eomcc_exp_neg (T : Matrix ι ι ℂ) : exp (-T) = (exp T)⁻¹ ∧ IsUnit (exp T) :=
  ⟨Matrix.exp_neg T, Matrix.isUnit_exp T⟩

/-- `H̄ = e^{−T} H e^{T}` and `H` have the same characteristic polynomial. -/
theorem eomcc_charpoly (H T : Matrix ι ι ℂ) : (transformed H T).charpoly = H.charpoly := by
  unfold transformed
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, exp_mul_exp_neg, Matrix.one_mul]

/-- `H̄ = e^{−T} H e^{T}` and `H` have the same spectrum (set of eigenvalues). -/
theorem eomcc_spectrum (H T : Matrix ι ι ℂ) : spectrum ℂ (transformed H T) = spectrum ℂ H := by
  ext E
  simp only [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, eomcc_charpoly]

/-- Right eigenvectors: `R ↦ e^{T} R` carries the nonzero right eigenvectors of `H̄` with
eigenvalue `E` exactly onto nonzero right eigenvectors of `H` with eigenvalue `E`. -/
theorem eomcc_right_eigenvector (H T : Matrix ι ι ℂ) (R : ι → ℂ) (E : ℂ) :
    (R ≠ 0 ∧ transformed H T *ᵥ R = E • R) ↔
      (exp T *ᵥ R ≠ 0 ∧ H *ᵥ (exp T *ᵥ R) = E • (exp T *ᵥ R)) := by
  have hNe : exp T *ᵥ R ≠ 0 ↔ R ≠ 0 := by
    refine not_congr ⟨fun h => ?_, fun h => by rw [h, Matrix.mulVec_zero]⟩
    have := congrArg (exp (-T) *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, expClusterInverse, Matrix.one_mulVec,
      Matrix.mulVec_zero] using this
  rw [hNe]
  constructor
  · rintro ⟨hR, hEig⟩
    refine ⟨hR, ?_⟩
    have := congrArg (exp T *ᵥ ·) hEig
    simpa only [transformed, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, exp_mul_exp_neg,
      Matrix.one_mul, Matrix.mulVec_smul] using this
  · rintro ⟨hR, hEig⟩
    refine ⟨hR, ?_⟩
    rw [transformed, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, expClusterInverse, Matrix.one_mulVec]

/-- Left eigenvectors: `L ↦ L e^{−T}` carries the nonzero left eigenvectors of `H̄` with
eigenvalue `E` exactly onto nonzero left eigenvectors of `H` with eigenvalue `E`. -/
theorem eomcc_left_eigenvector (H T : Matrix ι ι ℂ) (L : ι → ℂ) (E : ℂ) :
    (L ≠ 0 ∧ L ᵥ* transformed H T = E • L) ↔
      (L ᵥ* exp (-T) ≠ 0 ∧ (L ᵥ* exp (-T)) ᵥ* H = E • (L ᵥ* exp (-T))) := by
  have hNe : L ᵥ* exp (-T) ≠ 0 ↔ L ≠ 0 := by
    refine not_congr ⟨fun h => ?_, fun h => by rw [h, Matrix.zero_vecMul]⟩
    have := congrArg (· ᵥ* exp T) h
    simpa only [Matrix.vecMul_vecMul, expClusterInverse, Matrix.vecMul_one,
      Matrix.zero_vecMul] using this
  rw [hNe]
  constructor
  · rintro ⟨hL, hEig⟩
    refine ⟨hL, ?_⟩
    have := congrArg (· ᵥ* exp (-T)) hEig
    simpa only [transformed, Matrix.vecMul_vecMul, Matrix.mul_assoc, exp_mul_exp_neg,
      Matrix.mul_one, Matrix.smul_vecMul] using this
  · rintro ⟨hL, hEig⟩
    refine ⟨hL, ?_⟩
    rw [transformed, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hEig, Matrix.smul_vecMul,
      Matrix.vecMul_vecMul, expClusterInverse, Matrix.vecMul_one]

/-- The left–right pairing is preserved by the maps: `(L e^{−T}) · (e^{T} R) = L · R`. -/
theorem eomcc_pairing (T : Matrix ι ι ℂ) (L R : ι → ℂ) :
    (L ᵥ* exp (-T)) ⬝ᵥ (exp T *ᵥ R) = L ⬝ᵥ R := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, expClusterInverse, Matrix.vecMul_one]

/-- Biorthogonality: a left eigenvector and a right eigenvector of `H̄` belonging to distinct
eigenvalues have zero pairing `L · R = 0` (no complex conjugation). -/
theorem eomcc_biorthogonal (H T : Matrix ι ι ℂ) (L R : ι → ℂ) (E₁ E₂ : ℂ)
    (hLeft : L ᵥ* transformed H T = E₁ • L) (hRight : transformed H T *ᵥ R = E₂ • R)
    (hNe : E₁ ≠ E₂) : L ⬝ᵥ R = 0 := by
  have hKey : E₁ * (L ⬝ᵥ R) = E₂ * (L ⬝ᵥ R) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hLeft, ← Matrix.dotProduct_mulVec, hRight,
      dotProduct_smul, smul_eq_mul]
  have hZero : (E₁ - E₂) * (L ⬝ᵥ R) = 0 := by rw [sub_mul, hKey, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hNe)

/-- The Hermitian Hamiltonian `σ_z = [[1, 0], [0, −1]]` of the counterexample. -/
def eomccExampleH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The nilpotent cluster operator `T = [[0, 1], [0, 0]]` of the counterexample. -/
def eomccExampleT : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private theorem exampleT_sq : eomccExampleT ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eomccExampleT, sq]

private theorem exp_of_sq_eq_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ^ 2 = 0) :
    exp A = 1 + A := by
  have hPow : ∀ n, 2 ≤ n → A ^ n = 0 := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, hA, zero_mul]
  rw [congrFun (exp_eq_tsum ℂ) A, tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    rw [hPow n (by simp at hn; omega), smul_zero])]
  simp [Finset.sum_range_succ]

/-- `eomccExampleH` is Hermitian and `eomccExampleT` is nilpotent (`T² = 0`). -/
theorem eomccExample_hermitian_nilpotent :
    eomccExampleH.IsHermitian ∧ IsNilpotent eomccExampleT := by
  refine ⟨?_, ⟨2, exampleT_sq⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [eomccExampleH]

/-- For the example, `H̄ = e^{−T} H e^{T} = [[1, 2], [0, −1]]`. -/
theorem eomccExample_transformed :
    transformed eomccExampleH eomccExampleT = !![1, 2; 0, -1] := by
  have hNeg : (-eomccExampleT) ^ 2 = 0 := by rw [neg_sq, exampleT_sq]
  rw [transformed, exp_of_sq_eq_zero _ exampleT_sq, exp_of_sq_eq_zero _ hNeg]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [eomccExampleH, eomccExampleT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- `H̄` need not be Hermitian: for the Hermitian `H = σ_z` and the nilpotent
`T = [[0, 1], [0, 0]]`, `e^{−T} H e^{T}` is not Hermitian. -/
theorem eomcc_not_hermitian :
    ∃ H T : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧ IsNilpotent T ∧ ¬ (transformed H T).IsHermitian := by
  refine ⟨eomccExampleH, eomccExampleT, eomccExample_hermitian_nilpotent.1,
    eomccExample_hermitian_nilpotent.2, ?_⟩
  rw [eomccExample_transformed]
  intro h
  have := congrFun (congrFun h 1) 0
  simp at this

end Coelestis.ExcitedStates
