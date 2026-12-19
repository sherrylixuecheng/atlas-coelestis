import Coelestis.QuantumFieldTheory.SchwingerVertexNumerator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-!
A nonzero on-shell sandwich in the time/space plane. The incoming
momentum is (1,0), the outgoing momentum is (5/4,3/4), and the Pauli
matrix element for the spatial gamma matrix is nonzero.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory
open Matrix

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def outgoing : Mat := !![5/4, -(3/4); 3/4, -(5/4)]
private def incoming : Mat := !![1, 0; 0, -1]
private def spatialGamma : Mat := !![0, 1; -1, 0]

private noncomputable def sandwich : Mat →ₗ[ℝ] ℝ where
  toFun X := X 0 0 - X 1 0 / 3
  map_add' X Y := by simp; ring
  map_smul' t X := by simp; ring

private lemma left_on_shell (X : Mat) :
    sandwich (outgoing * X) = (1 : ℝ) • sandwich X := by
  simp [sandwich, outgoing, vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma right_on_shell (X : Mat) :
    sandwich (X * incoming) = (1 : ℝ) • sandwich X := by
  simp [sandwich, incoming, Matrix.mul_apply, Fin.sum_univ_two]

private lemma outgoing_anticomm :
    spatialGamma * outgoing + outgoing * spatialGamma = (2 * (3/4 : ℝ)) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outgoing, spatialGamma, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma incoming_anticomm :
    spatialGamma * incoming + incoming * spatialGamma = (2 * (0 : ℝ)) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [incoming, spatialGamma, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma momentum_anticomm :
    incoming * outgoing + outgoing * incoming = (2 * (5/4 : ℝ)) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outgoing, incoming, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example : sandwich (schwingerPauliStructure outgoing incoming spatialGamma) = -(1/24) := by
  norm_num [sandwich, schwingerPauliStructure, outgoing, incoming, spatialGamma,
    Matrix.mul_apply, Fin.sum_univ_two]

example : sandwich (schwingerContractedNumerator outgoing incoming spatialGamma (3/4) 0
    1 (1/4) (1/4)) = 35/48 := by
  have h := schwinger_symmetric_vertex_numerator sandwich outgoing incoming spatialGamma
    1 (3/4) 0 (5/4) (1/4) (1/4)
    left_on_shell right_on_shell outgoing_anticomm incoming_anticomm momentum_anticomm
  norm_num [sandwich, schwingerPauliStructure, outgoing, incoming, spatialGamma,
    Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  linarith

end CoelestisTest.QuantumFieldTheory
