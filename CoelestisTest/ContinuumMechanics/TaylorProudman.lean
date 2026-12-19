import Coelestis.ContinuumMechanics.TaylorProudman

/-!
# FL-21 tests

The pressure `p=-y` drives a horizontal unit current with nonconstant vertical
velocity `w=x`. The theorem is applicable and the full velocity is axial invariant.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

example (x y z z' : ℝ) :
    let u := fun _ _ _ : ℝ => (1 : ℝ)
    let v := fun _ _ _ : ℝ => (0 : ℝ)
    let w := fun a _ _ : ℝ => a
    u x y z = u x y z' ∧ v x y z = v x y z' ∧ w x y z = w x y z' := by
  dsimp only
  refine taylorProudman_axial_invariance (fun _ y _ => -y) (fun _ _ _ => 1)
    (fun _ _ _ => 0) (fun a _ _ => a) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y z z'
  all_goals norm_num [deriv.neg]
  intro a b
  exact hasDerivAt_const b (-a)

end Coelestis.ContinuumMechanics.Test
