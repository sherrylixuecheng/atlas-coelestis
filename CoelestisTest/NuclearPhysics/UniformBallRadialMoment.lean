import Coelestis.NuclearPhysics.UniformBallRadialMoment

open Coelestis.NuclearPhysics

open MeasureTheory

example : uniformBallRadialMoment 2 2 = 12 / 5 := by
  rw [uniform_ball_radial_moment (by norm_num)]
  norm_num

example :
    (∫ ω : Unit, (uniformBallRadialMoment 1 1 * (fun _ : Unit =>
      Real.sqrt (1 / (4 * Real.pi))) ω) ^ 2 ∂(Measure.dirac ())) =
      9 / (64 * Real.pi) := by
  rw [uniform_ball_angular_radial_factor _ _ (by norm_num) 1]
  · norm_num
    ring
  · rw [integral_dirac]
    exact Real.sq_sqrt (by positivity)
