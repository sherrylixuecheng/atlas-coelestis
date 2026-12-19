import Coelestis.SolidState.PointGroupLifts

/-! SS-12 · Check both lifts over the identity and the two largest inversion pairs. -/

set_option autoImplicit false
namespace Coelestis.SolidState
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

example : cpgDouble ({1} : Set Mat₃) = {1, -1} := by
  ext R
  simp [cpgDouble, neg_eq_iff_eq_neg]

example : ∃ s : Mat₃ → Bool, s 1 = false ∧
    ({1} : Set Mat₃) = cpgSignedLift (cpgRotations {1}) s := by
  have hi : (-1 : Mat₃) ∉ ({1} : Set Mat₃) := by
    intro h
    have hd := congrArg Matrix.det (Set.mem_singleton_iff.mp h)
    norm_num [Matrix.det_neg] at hd
  obtain ⟨s, hs, _, he⟩ := cpg_signed_lift {1} (Set.finite_singleton _) (by simp)
    (by simp) (by simp [Matrix.mem_orthogonalGroup_iff']) hi
  exact ⟨s, hs, he⟩

example : cpgRealSet 26 = cpgDouble (cpgRealSet 23) := cpg_double_table 8
example : cpgRealSet 31 = cpgDouble (cpgRealSet 29) := cpg_double_table 10

end Coelestis.SolidState
