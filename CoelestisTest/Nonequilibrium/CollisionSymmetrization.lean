import Coelestis.Nonequilibrium.CollisionSymmetrization

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

example (x : Unit) : taggedH (fun _ => 1) (fun _ => 3) (fun _ => 1) (fun _ => 1) x = -2 := by
  norm_num [taggedH]

example : collisionEntropyDissipation MeasureTheory.Measure.count
    (fun _ : Unit => 1) (fun _ => 2) (fun _ => 2) = 0 := by
  simp [collisionEntropyDissipation, collisionEntropyPair]

/-- Non-vacuity on a one-point collision space with identity exchanges: positive
densities `f = g = 2`, outgoing pair product `b = 4` and kernel `K = 1` satisfy every
hypothesis (microscopic reversibility forces `b = f g` here). -/
example :=
  collision_symmetrization (MeasureTheory.Measure.dirac ()) (MeasurableEquiv.refl Unit)
    (MeasurableEquiv.refl Unit) (MeasureTheory.MeasurePreserving.id _)
    (MeasureTheory.MeasurePreserving.id _) (fun _ => 1) (fun _ => (2 : ℝ)) (fun _ => 2)
    (fun _ => 4) (fun _ => two_pos) (fun _ => two_pos) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    MeasureTheory.Integrable.of_finite

/-- Known answer: an off-equilibrium tagged contribution, `K (b - a)(1 + log f)` with
`a = 4`, `b = 1`, `f = 1`, equals `-3`. -/
example (x : Unit) : taggedH (fun _ => 1) (fun _ => 4) (fun _ => 1) (fun _ => 1) x = -3 := by
  norm_num [taggedH]

end Coelestis.Nonequilibrium
