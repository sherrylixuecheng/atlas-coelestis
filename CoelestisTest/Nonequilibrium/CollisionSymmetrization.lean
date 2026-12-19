import Coelestis.Nonequilibrium.CollisionSymmetrization

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

example (x : Unit) : taggedH (fun _ => 1) (fun _ => 3) (fun _ => 1) (fun _ => 1) x = -2 := by
  norm_num [taggedH]

example : collisionEntropyDissipation MeasureTheory.Measure.count
    (fun _ : Unit => 1) (fun _ => 2) (fun _ => 2) = 0 := by
  simp [collisionEntropyDissipation, collisionEntropyPair]

end Coelestis.Nonequilibrium
