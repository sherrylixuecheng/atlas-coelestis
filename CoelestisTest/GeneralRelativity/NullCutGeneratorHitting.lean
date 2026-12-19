import Coelestis.GeneralRelativity.NullCutGeneratorHitting

/-! GR-27 witness for straight generators with time equal to affine parameter. -/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

example : ∃! t : ℝ, t ∈ Icc (1 : ℝ) (1 + (3 - 1) / 1) ∧ t = 3 := by
  apply null_cut_later_hitting_parameter (fun t => t) 1 1 3
    differentiable_id zero_lt_one
  · intro t
    simpa using (hasDerivAt_id' t).deriv.ge
  · norm_num

example : (3 : ℝ) ∈ Icc 1 (1 + (3 - 1) / 1) := by norm_num

end Coelestis.GeneralRelativity
