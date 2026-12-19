import Coelestis.SolidElectronic.PeriodicRingStress

open Coelestis.SolidElectronic

example : periodicRingRayleigh 2 3 (fun _ : Fin 4 => (1 : ℂ)) = 2 := by
  norm_num [periodicRingRayleigh, ringNormSq]

example : HasDerivAt (fun s : ℝ => sInf ((periodicRingRayleigh s 1) ''
      {u : Fin 4 → ℂ | 0 < ringNormSq u}) / 2) (1 / 2) 0 := by
  exact periodic_ring_strain_stress 3 id (fun _ => 1) 0 1 2
    (fun _ => by norm_num) (hasDerivAt_id 0) (by norm_num)
