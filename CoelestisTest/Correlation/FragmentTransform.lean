import Coelestis.Correlation.FragmentTransform

/-! # Independent scalar fragment Hamiltonians with nonzero cluster amplitudes. -/
namespace CoelestisTest.Correlation

open Coelestis.Correlation FQChem.VariationalMethods Matrix

example (HA HB TA TB : Matrix Unit Unit ℂ) :
    transformed (HA + HB) (TA + TB) = transformed HA TA + transformed HB TB := by
  have hc (A B : Matrix Unit Unit ℂ) : Commute A B := by
    show A * B = B * A
    ext i j
    cases i
    cases j
    simp [Matrix.mul_apply, mul_comm]
  exact cc_fragment_additivity HA HB TA TB (hc TA TB) (hc HA TB) (hc HB TA)

example (H : Matrix Unit Unit ℂ) : transformed H 0 = H := by simp [transformed]

end CoelestisTest.Correlation

namespace FTTest
open Coelestis.Correlation FQChem.VariationalMethods Matrix
open scoped Kronecker

private theorem kron_commute (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

-- Two qubit fragments: H_A = X ⊗ 1, T_A = Z ⊗ 1 (non-commuting within the fragment),
-- H_B = 1 ⊗ X, T_B = 1 ⊗ Z; cross-fragment operators commute.
example :
    transformed (!![0, 1; 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![0, 1; 1, 0])
      (!![1, 0; 0, -1] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![1, 0; 0, -1]) =
      transformed (!![0, 1; 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (!![1, 0; 0, -1] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        transformed ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![0, 1; 1, 0])
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![1, 0; 0, -1]) :=
  cc_fragment_additivity _ _ _ _ (kron_commute _ _) (kron_commute _ _) (kron_commute _ _).symm

-- The fragment pair is genuinely non-commuting inside fragment A.
example : ¬ Commute (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) !![1, 0; 0, -1] := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

end FTTest
