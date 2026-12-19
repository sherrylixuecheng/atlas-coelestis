import Coelestis.Microstructure.AllenCahnRadialTrapping

open Coelestis.Microstructure

example (ε t : ℝ) : acRadialWave ε (fun _ => 3) (t,3) = 0 := by
  simp [acRadialWave, allenCahnWave]

example (ε t x : ℝ) (he : 0 < ε) :
    deriv (fun s => acRadialWave ε (fun _ => 3) (s,x)) t -
      (deriv (deriv (fun y => acRadialWave ε (fun _ => 3) (t,y))) x +
        0 / x * deriv (fun y => acRadialWave ε (fun _ => 3) (t,y)) x +
        1 / ε ^ 2 * (acRadialWave ε (fun _ => 3) (t,x) -
        acRadialWave ε (fun _ => 3) (t,x) ^ 3)) = 0 := by
  rw [ac_radial_residual he _ t x 0 0 (hasDerivAt_const t (3 : ℝ))]
  ring
