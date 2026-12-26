import Coelestis.ExcitedStates.TruncatedEOMComplex

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # ES-02: the block entries, and the failure of invariance of the truncated space. -/

set_option autoImplicit false

namespace CoelestisTest.ExcitedStates

open Coelestis.ExcitedStates Coelestis.Correlation Matrix FQChem.VariationalMethods

example : truncEOMBlock 0 1 = -(1 / 2) ∧ truncEOMBlock 1 0 = 1 / 2 := by
  rw [truncEOMBlock, truncCC_transformed]
  constructor <;> simp

/-- The singles are coupled to the omitted double excitation. -/
example : transformed truncCCHamiltonian truncCCCluster 3 1 ≠ 0 := by
  rw [truncCC_transformed]
  norm_num

/-- The reality theorem applies to a diagonal Hermitian matrix with eigenvalue `2`. -/
example (T : Matrix (Fin 1) (Fin 1) ℂ) (R : Fin 1 → ℂ) (E : ℂ) (hR : R ≠ 0)
    (h : transformed (diagonal fun _ => 2) T *ᵥ R = E • R) : E.im = 0 :=
  transformed_eigenvalue_real (by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.conjTranspose_apply]) hR h

end CoelestisTest.ExcitedStates
