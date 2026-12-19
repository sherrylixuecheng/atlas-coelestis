import Coelestis.Organic.ExactTetrahedralAffine

/-! # A reference tetrahedron under a shear, a reversing dilation, and a collapse. -/
namespace CoelestisTest.Organic

open Coelestis.Organic TetraStereo.OneCenter CertifiedLocalizedCIPInput

private def p : CartesianPoint3 := ⟨1, 0, 0⟩
private def q : CartesianPoint3 := ⟨0, 1, 0⟩
private def r : CartesianPoint3 := ⟨0, 0, 1⟩
private def s : CartesianPoint3 := ⟨0, 0, 0⟩
private def shear : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; 0, 1, 0; 0, 0, 1]
private def reversing : Matrix (Fin 3) (Fin 3) ℚ := !![-2, 0, 0; 0, 1, 0; 0, 0, 1]
private def collapse : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
private def shift : Fin 3 → ℚ := ![2, -1, 3]

example : descriptorOfPriorityOrderedPoints? [p, q, r, s] = some RS.S := by decide +kernel

example : descriptorOfPriorityOrderedPoints? ([p, q, r, s].map
    (transformTetrahedralPoint shear shift)) = some RS.S := by
  rw [tetrahedral_descriptor_affine]
  have hDet : shear.det = 1 := by norm_num [shear, Matrix.det_fin_three]
  rw [hDet]
  decide +kernel

example : descriptorOfPriorityOrderedPoints? ([p, q, r, s].map
    (transformTetrahedralPoint reversing shift)) = some RS.R := by
  rw [tetrahedral_descriptor_affine]
  have hDet : reversing.det = -2 := by norm_num [reversing, Matrix.det_fin_three]
  rw [hDet]
  decide +kernel

example : descriptorOfPriorityOrderedPoints? ([p, q, r, s].map
    (transformTetrahedralPoint collapse shift)) = none := by
  rw [tetrahedral_descriptor_affine]
  have hDet : collapse.det = 0 := by norm_num [collapse, Matrix.det_fin_three]
  simp [hDet]

end CoelestisTest.Organic
