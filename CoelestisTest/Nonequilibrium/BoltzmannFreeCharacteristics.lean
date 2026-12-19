import Coelestis.Nonequilibrium.BoltzmannFreeCharacteristics

open Coelestis.Nonequilibrium

example : (fun t : ℝ => 2 - t) 3 = (2 : ℝ) - (3 : ℝ) • (1 : ℝ) :=
  free_backward_characteristic (p := fun t : ℝ => 2 - t) (2 : ℝ) 1 (by norm_num)
    (fun t => by simpa using (hasDerivAt_id t).const_sub (2 : ℝ)) 3
