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

end Coelestis.QuantumFieldTheory
