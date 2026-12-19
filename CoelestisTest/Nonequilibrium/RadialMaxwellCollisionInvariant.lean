import Coelestis.Nonequilibrium.RadialMaxwellCollisionInvariant

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

example : radialCollisionEnergy (3, 4) = 25 := by norm_num [radialCollisionEnergy]

example (x : ℝ) (hx : 0 ≤ x) : -x = -(0 : ℝ) + (-1) * x := by
  apply radial_collision_invariant_affine (fun e => -e) (fun _ => -1) _ _ x hx
  · intro e
    change HasDerivAt (-(id : ℝ → ℝ)) (-1) e
    exact (hasDerivAt_id e).neg
  · intro u v a b _ h
    linarith

end Coelestis.Nonequilibrium
