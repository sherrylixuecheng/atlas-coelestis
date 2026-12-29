import Coelestis.SolidState.PrimitiveTetragonalHolohedry

open Coelestis.SolidState

/-- This basal quarter-turn is an integral isometry when the axial length
is longer than the basal length. -/
example : primitiveTetragonalPreservesGram 1 4 (!![0, -1, 0; 1, 0, 0; 0, 0, 1] :
    Matrix (Fin 3) (Fin 3) ℤ) := by
  apply (primitive_tetragonal_gram_stabilizer 1 4 (by norm_num) (by norm_num) (by norm_num) _).mpr
  refine ⟨(true, ![false, true, false]), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [primitiveTetragonalMatrix, tetragonalAxisSign]

/-- The squashed cell also has sixteen integral Gram isometries. -/
example : Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
    primitiveTetragonalPreservesGram 4 1 M} = 16 :=
  primitive_tetragonal_gram_stabilizer_card 4 1 (by norm_num) (by norm_num) (by norm_num)

/-- Even when the axial length is shorter, exchanging it with a basal axis
changes the Gram form. -/
example : ¬ primitiveTetragonalPreservesGram 4 1 (!![0, 0, 1; 0, 1, 0; 1, 0, 0] :
    Matrix (Fin 3) (Fin 3) ℤ) := by
  intro h
  have h00 := h 0 0
  norm_num [orthorhombicGram, Fin.sum_univ_three] at h00

/-- At the cubic boundary the same interchange does preserve the Gram
form, showing why distinct basal and axial lengths are required. -/
example : primitiveTetragonalPreservesGram 1 1 (!![0, 0, 1; 0, 1, 0; 1, 0, 0] :
    Matrix (Fin 3) (Fin 3) ℤ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [orthorhombicGram, Fin.sum_univ_three]
