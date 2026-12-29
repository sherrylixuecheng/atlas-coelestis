import Coelestis.ContinuumMechanics.CauchyTetrahedronFaceAreas

/-!
# FL-04 · Coordinates of a reflected tetrahedron

At plane offset two thirds, the selected normal gives intercepts
−1, 1 and 2. The inclined face has area three halves and the
third coordinate face has area one half.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.ContinuumMechanics

private noncomputable def reflectedNormal : Fin 3 → ℝ := ![-2 / 3, 2 / 3, 1 / 3]

private theorem reflectedNormal_nonzero (i : Fin 3) : reflectedNormal i ≠ 0 := by
  fin_cases i <;> norm_num [reflectedNormal]

private theorem reflectedNormal_unit : (∑ i, reflectedNormal i ^ 2) = 1 := by
  norm_num [Fin.sum_univ_three, reflectedNormal]

example :
    cauchyTetraFaceVector reflectedNormal (2 / 3) none = ![1, -1, -1 / 2] := by
  rw [(cauchy_tetrahedron_face_vectors reflectedNormal (2 / 3) reflectedNormal_nonzero).1]
  funext i
  fin_cases i <;> norm_num [reflectedNormal, Pi.smul_apply, smul_eq_mul]

example :
    cauchyTetraFaceArea reflectedNormal (2 / 3) none = 3 / 2 ∧
      cauchyTetraFaceArea reflectedNormal (2 / 3) (some 2) = 1 / 2 := by
  have h := cauchy_tetrahedron_face_area_ratios reflectedNormal (2 / 3) reflectedNormal_nonzero
    reflectedNormal_unit (by norm_num)
  have ha : cauchyTetraFaceArea reflectedNormal (2 / 3) none = 3 / 2 := by
    rw [h.1]
    norm_num [reflectedNormal]
  refine ⟨ha, ?_⟩
  rw [h.2.2 2, ha]
  norm_num [reflectedNormal]

end Coelestis.ContinuumMechanics
