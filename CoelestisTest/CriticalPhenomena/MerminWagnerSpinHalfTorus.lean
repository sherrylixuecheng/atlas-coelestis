import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfTorus
import Coelestis.AdvancedQuantum.HardyMerminPeres

set_option autoImplicit false
open Coelestis.CriticalPhenomena

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : MWSquareSpinHalf 2 1 1 ι) :
    (mwSquareMagnetization S)^2 * (Real.pi^2 * merminWagnerSquareModes 1 Real.pi 1) ≤
      Real.pi^2 := by
  have h := mw_square_spin_half_finite S (by norm_num) (by norm_num) 1 (by norm_num)
  convert h using 1 <;> norm_num <;> ring

open Matrix Coelestis.AdvancedQuantum
open scoped Matrix

private noncomputable def oneSiteX : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℝ) • pmPauliX
private noncomputable def oneSiteY : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℝ) • pmPauliY
private noncomputable def oneSiteZ : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℝ) • pmPauliZ

private theorem half_pauli_square (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = 1) :
    ((1/2 : ℝ) • A) * ((1/2 : ℝ) • A) = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [smul_mul_assoc, mul_smul_comm, hA, smul_smul]
  norm_num

private noncomputable def oneSiteTorus : MWSquareSpinHalf 1 1 0 (Fin 2) := by
  refine ⟨fun _ => oneSiteX, fun _ => oneSiteY, fun _ => oneSiteZ, ?_,
    fun _ => by simp [oneSiteY, Matrix.conjTranspose_smul, pmPauliY_isHermitian.eq],
    fun _ => by simp [oneSiteZ, Matrix.conjTranspose_smul, pmPauliZ_isHermitian.eq],
    fun _ => half_pauli_square _ pmPauliY_mul_self,
    fun _ => half_pauli_square _ pmPauliZ_mul_self,
    fun _ => -(3/2), fun _ => 1/2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two],
    fun _ _ => by norm_num, ?_⟩
  · constructor
    · intro i
      simp [oneSiteX, Matrix.conjTranspose_smul, pmPauliX_isHermitian.eq]
    · intro i j
      simp only [Ring.lie_def, sub_self]
    · intro i
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [oneSiteX, oneSiteY, oneSiteZ, pmPauliX, pmPauliY, pmPauliZ,
          Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.I_sq] <;> ring
    · intro i
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [oneSiteX, oneSiteY, oneSiteZ, pmPauliX, pmPauliY, pmPauliZ,
          Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
  · have hx : oneSiteX * oneSiteX = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      half_pauli_square _ pmPauliX_mul_self
    have hy : oneSiteY * oneSiteY = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      half_pauli_square _ pmPauliY_mul_self
    have hz : oneSiteZ * oneSiteZ = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      half_pauli_square _ pmPauliZ_mul_self
    simp only [mwSquareSpinHamiltonian, hx, hy, hz, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, add_zero, Fintype.sum_unique]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Complex.real_smul]

example : mwSquareMagnetization oneSiteTorus = 0 := by
  norm_num [mwSquareMagnetization, oneSiteTorus, mwAverage, oneSiteZ, Fintype.sum_unique,
    Fin.sum_univ_two, Matrix.smul_apply, pmPauliZ, Complex.real_smul, Complex.mul_re]
