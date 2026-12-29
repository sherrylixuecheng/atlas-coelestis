import Coelestis.Elasticity.HertzBoussinesqRimContinuity

set_option autoImplicit false

open Real Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

-- A positive pressure on the unit disk has a nonzero rim potential and dominates the value at 2.
example : 0 < hertzRadialPotential 1 1 1 ∧ hertzRadialPotential 1 1 2 ≤ hertzRadialPotential 1 1 1 := by
  constructor
  · unfold hertzRadialPotential
    rw [hertz_boussinesq_integral_edge 1 1 (by norm_num)]
    positivity
  · exact hertz_radialPotential_antitone_exterior (p₀ := 1) (a := 1)
      (by norm_num) (by norm_num) (show (1 : ℝ) ∈ Ici 1 by norm_num)
      (show (2 : ℝ) ∈ Ici 1 by norm_num) (by norm_num)

-- Direct evaluation of the same definition at the center gives the interior known answer.
example : hertzRadialPotential 1 1 0 = π ^ 2 / 2 := by
  unfold hertzRadialPotential
  rw [hertz_boussinesq_integral_eq 1 1 0 (by norm_num) (by norm_num) (by norm_num)]
  ring

end Coelestis.Elasticity
