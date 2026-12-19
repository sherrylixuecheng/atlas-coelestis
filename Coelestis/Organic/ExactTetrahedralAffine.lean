import TetraStereo.OneCenter.AuthoritativeLocalizedTetrahedralDescriptor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# OR-11 · Affine consistency of the exact tetrahedral descriptor

The four supplied positions are in fixed descending ligand priority. The exact
rational orientation determinant scales by the determinant of the linear part
of an affine transform. The points are transformed actively in a fixed
right-handed frame. The executable priority-ordered reader preserves R/S for
positive determinant and swaps it for negative determinant. Singular transforms
produce zero oriented volume and refusal. The ligand order is supplied to the reader.
-/

namespace Coelestis.Organic

open TetraStereo.OneCenter CertifiedLocalizedCIPInput

/-- Act on the exact coordinates by `x ↦ A x + b`. -/
def transformTetrahedralPoint (A : Matrix (Fin 3) (Fin 3) ℚ) (b : Fin 3 → ℚ)
    (p : CartesianPoint3) : CartesianPoint3 :=
  let q := A.mulVec ![p.x, p.y, p.z] + b
  ⟨q 0, q 1, q 2⟩

/-- The signed rational volume of the priority-ordered points scales by the
linear determinant for any shared affine coordinate transform. -/
theorem tetrahedral_volume_affine (A : Matrix (Fin 3) (Fin 3) ℚ) (b : Fin 3 → ℚ)
    (p q r s : CartesianPoint3) :
    CartesianPoint3.orientedVolume (transformTetrahedralPoint A b p)
      (transformTetrahedralPoint A b q) (transformTetrahedralPoint A b r)
      (transformTetrahedralPoint A b s) =
    CartesianPoint3.orientedVolume p q r s * A.det := by
  simp [CartesianPoint3.orientedVolume, transformTetrahedralPoint, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.det_fin_three]
  ring

/-- The executable reader is equivariant under every rational affine transform,
including loss of a descriptor under singular maps. -/
theorem tetrahedral_descriptor_affine (A : Matrix (Fin 3) (Fin 3) ℚ) (b : Fin 3 → ℚ)
    (p q r s : CartesianPoint3) :
    descriptorOfPriorityOrderedPoints? ([p, q, r, s].map (transformTetrahedralPoint A b)) =
      if A.det = 0 then none else
      if A.det < 0 then (descriptorOfPriorityOrderedPoints? [p, q, r, s]).map RS.swap
      else descriptorOfPriorityOrderedPoints? [p, q, r, s] := by
  simp only [List.map_cons, List.map_nil, descriptorOfPriorityOrderedPoints?,
    tetrahedral_volume_affine]
  generalize CartesianPoint3.orientedVolume p q r s = v
  generalize A.det = d
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [ite_eq_right (ne_of_lt hd), ite_eq_left hd]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [descriptorOfOrientedVolume?, hv, mul_pos_of_neg_of_neg hv hd,
        not_lt_of_ge (mul_pos_of_neg_of_neg hv hd).le, RS.swap]
    · simp [descriptorOfOrientedVolume?]
    · simp [descriptorOfOrientedVolume?, not_lt_of_ge hv.le, hv,
        mul_neg_of_pos_of_neg hv hd, RS.swap]
  · simp [descriptorOfOrientedVolume?]
  · rw [ite_eq_right (ne_of_gt hd), ite_eq_right (not_lt_of_ge hd.le)]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [descriptorOfOrientedVolume?, hv, mul_neg_of_neg_of_pos hv hd]
    · simp [descriptorOfOrientedVolume?]
    · simp [descriptorOfOrientedVolume?, hv, not_lt_of_ge hv.le, mul_pos hv hd,
        not_lt_of_ge (mul_pos hv hd).le]

end Coelestis.Organic
