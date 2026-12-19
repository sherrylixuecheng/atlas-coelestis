import Coelestis.NuclearPhysics.BohrWheelerQuadrupole

open Coelestis.NuclearPhysics

example : 0 < quadrupoleEnergyChange 5 5 (1 / 10) :=
  (bohr_wheeler_quadrupole_threshold (by norm_num) (by norm_num)).1.mpr
    (by norm_num [liquidDropFissility])

example : quadrupoleEnergyChange 5 10 (1 / 10) = 0 :=
  (bohr_wheeler_quadrupole_threshold (by norm_num) (by norm_num)).2.1.mpr
    (by norm_num [liquidDropFissility])

example : quadrupoleEnergyChange 5 15 (-1 / 10) < 0 :=
  (bohr_wheeler_quadrupole_threshold (by norm_num) (by norm_num)).2.2.mpr
    (by norm_num [liquidDropFissility])

example : quadrupoleEnergyChange 5 15 (-1 / 10) = -1 / 100 := by
  norm_num [quadrupoleEnergyChange]
