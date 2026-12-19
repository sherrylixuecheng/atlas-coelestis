import Coelestis.Microstructure.CahnHilliardQuarticCoarsening

open Coelestis.Microstructure Coelestis.PhaseTransformations

example : cahnHilliardMass 32 (fun _ _ => 0) 0 = 0 := by
  simp [cahnHilliardMass]

-- The homogeneous zero state is excluded by the initial energy cutoff.
example : cahnHilliardEnergy chQuarticWell 2 32 (fun _ _ => 0) 0 > 32 / 4 := by
  norm_num [cahnHilliardEnergy, chQuarticWell, intervalIntegral.integral_const, smul_eq_mul]
