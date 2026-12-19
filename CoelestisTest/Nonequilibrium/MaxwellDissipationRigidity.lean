import Coelestis.Nonequilibrium.MaxwellDissipationRigidity

open Coelestis.Nonequilibrium BoltzmannGaussian

example : ‖gasVelocity 2 (-3) 1‖ ^ 2 = 14 := by
  rw [gas_velocity_energy]
  norm_num

example (p : GasCollision) :
    let f := fun v : Velocity3 => Real.exp (1 + 2 * v 0 - v 1 - ‖v‖^2)
    gasIncoming f p = gasOutgoing f p := by
  intro f
  apply gas_balance_of_maxwellian
  refine ⟨1, 2, -1, 0, 1, one_pos, fun v => ?_⟩
  unfold f
  congr 1
  ring
