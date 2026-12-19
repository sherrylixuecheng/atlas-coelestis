import Coelestis.Astrophysics.PowerLawParticleHorizon

/-!
# Tests for the power-law particle horizon

* Known answer: `a(3) = 3² = 9` for `p = 2`.
* Radiation era `p = 1/2`: proper horizon `2t`; matter era `p = 2/3`: proper horizon `3t`.
* Comoving horizon at `t = 1` for radiation: `2`.
* Divergence: `p = 1` (coasting universe) has no particle horizon.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open MeasureTheory

example : powerLawScale 2 3 = 9 := by
  unfold powerLawScale; norm_num

example (t : ℝ) (ht : 0 < t) : powerLawScale (1 / 2) t * powerLawComovingHorizon (1 / 2) t = 2 * t := by
  rw [(power_law_particle_horizon (by norm_num) ht).2.2]; ring

example (t : ℝ) (ht : 0 < t) : powerLawScale (2 / 3) t * powerLawComovingHorizon (2 / 3) t = 3 * t := by
  rw [(power_law_particle_horizon (by norm_num) ht).2.2]; ring

example : powerLawComovingHorizon (1 / 2) 1 = 2 := by
  rw [(power_law_particle_horizon (by norm_num) one_pos).2.1]; norm_num

example : ¬ IntervalIntegrable (fun τ => 1 / powerLawScale 1 τ) volume 0 1 :=
  power_law_horizon_diverges le_rfl one_pos

end Coelestis.Astrophysics
