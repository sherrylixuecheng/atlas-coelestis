import Coelestis.SolidState.PointGroupSigns

/-! SS-12 · Test the classification on an actual signed lift, the inversion group. -/
set_option autoImplicit false
namespace Coelestis.SolidState
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ

example : ∃! k : Fin 32, CpgConj ({1, -1} : Set RM) (cpgRealSet k) := by
  refine cpg_classification_of_rotation_image {1,-1} ((Set.finite_singleton _).insert _)
    (by simp) ?mul ?orth 0 ?rot
  case rot =>
    refine ⟨1, by simp [Matrix.mem_orthogonalGroup_iff'], ?_⟩
    have hr : cpgRotations ({1, -1} : Set RM) = {1} := by
      ext R
      simp only [cpgRotations, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        neg_eq_iff_eq_neg, neg_neg]
      constructor
      · rintro ⟨hd, (h | h) | (h | h)⟩ <;> first | exact h | (rw [h] at hd; norm_num [Matrix.det_neg] at hd)
      · rintro rfl
        simp
    have h0 : cpgElems (cpgRotationIndex 0) = [1] := by decide +kernel
    simp [hr, cpgRealSet, cpgRealFinset, h0, cpgEmbed,
      Matrix.mul_nonsing_inv _ (cpgBasis_isUnit_det _)]
  case mul =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl) S (rfl | rfl) <;> simp
  case orth =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl) <;> simp [Matrix.mem_orthogonalGroup_iff']

end Coelestis.SolidState
