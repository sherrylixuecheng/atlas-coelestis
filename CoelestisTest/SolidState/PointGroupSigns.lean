import Coelestis.SolidState.PointGroupSigns

/-! SS-12 · Test the classification on an actual signed lift, the inversion group. -/
set_option autoImplicit false
namespace Coelestis.SolidState
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ

/-- Known answer: the rotation part of the inversion group `{1, -1}` is trivial,
since `det (-1) = -1` for 3 × 3 matrices. -/
private lemma inversion_rotations : cpgRotations ({1, -1} : Set RM) = {1} := by
  ext R
  simp only [cpgRotations, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    neg_eq_iff_eq_neg, neg_neg]
  constructor
  · rintro ⟨hd, (h | h) | (h | h)⟩ <;> first | exact h | (rw [h] at hd; norm_num [Matrix.det_neg] at hd)
  · rintro rfl
    simp

/-- Known answer: the first rotation image (`1`) has the identity as its only element. -/
private lemma trivial_rotation_elems : cpgElems (cpgRotationIndex 0) = [1] := by decide +kernel

/-- Known answer: inversion is not a proper rotation. -/
example : (-1 : RM) ∉ cpgRotations ({1, -1} : Set RM) := by
  rw [inversion_rotations, Set.mem_singleton_iff]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

-- Witness: the inversion group `{1, -1}` is finite, closed, orthogonal and its
-- rotation image is conjugate to row 0, so the theorem classifies it uniquely.

example : ∃! k : Fin 32, CpgConj ({1, -1} : Set RM) (cpgRealSet k) := by
  refine cpg_classification_of_rotation_image {1,-1} ((Set.finite_singleton _).insert _)
    (by simp) ?mul ?orth 0 ?rot
  case rot =>
    refine ⟨1, by simp [Matrix.mem_orthogonalGroup_iff'], ?_⟩
    simp [inversion_rotations, cpgRealSet, cpgRealFinset, trivial_rotation_elems, cpgEmbed,
      Matrix.mul_nonsing_inv _ (cpgBasis_isUnit_det _)]
  case mul =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl) S (rfl | rfl) <;> simp
  case orth =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl) <;> simp [Matrix.mem_orthogonalGroup_iff']

end Coelestis.SolidState
