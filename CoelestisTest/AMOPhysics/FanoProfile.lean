import Coelestis.AMOPhysics.FanoProfile

/-! Known answers for an asymmetric line and the zero-asymmetry case. -/

namespace Coelestis.AMOPhysics.Test

example : fanoProfile 2 0 = 4 := by
  norm_num [fanoProfile]

example : fanoProfile 2 (-2) = 0 ∧ fanoProfile 2 (1 / 2) = 5 := by
  constructor
  · exact (fano_profile_min 2 (-2)).2.mpr rfl
  · have h := (fano_profile_max 2 (1 / 2)).2.mpr (by norm_num)
    norm_num at h
    exact h

example (ε : ℝ) : fanoProfile 0 ε < 1 := by
  have h := fano_profile_max 0 ε
  simp at h
  exact lt_of_le_of_ne h.1 h.2

end Coelestis.AMOPhysics.Test
