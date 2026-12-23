import Coelestis.QuantumFieldTheory.WardInteractingInverse

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : HasDerivAt (fun t : ℝ => (1 + t) * 2 * (1 - t)) 0 0 := by
  have hU : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
    simpa [id] using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hV : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    simpa [id] using (hasDerivAt_id (0 : ℝ)).const_sub 1
  convert ward_inverse_group_variation _ _ (2 : ℝ) 1 hU hV (by norm_num) (by norm_num)
    using 1 <;> norm_num

/-- Non-commutative known answer in the quaternions: `U t = 1 + t i`, `V t = 1 - t i`,
`B = j` give the commutator `i j - j i = 2k`. -/
example : HasDerivAt
    (fun t : ℝ => (1 + t • (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) * ⟨0, 0, 1, 0⟩ *
      (1 - t • (⟨0, 1, 0, 0⟩ : Quaternion ℝ))) ⟨0, 0, 0, 2⟩ 0 := by
  set X : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  have hU : HasDerivAt (fun t : ℝ => 1 + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add 1
  have hV : HasDerivAt (fun t : ℝ => 1 - t • X) (-X) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_sub 1
  convert ward_inverse_group_variation _ _ (⟨0, 0, 1, 0⟩ : Quaternion ℝ) X hU hV
    (by simp) (by simp) using 1
  ext <;> simp [X] <;> norm_num

end Coelestis.QuantumFieldTheory
