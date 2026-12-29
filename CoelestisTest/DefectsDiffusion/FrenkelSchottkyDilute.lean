import Coelestis.DefectsDiffusion.FrenkelSchottkyDilute

/-!
# Tests for DD-04 · dilute limits of Frenkel and Schottky pair numbers

1. **Non-vacuity**: both limit theorems apply with `N = N' = kT = 1`.
2. **Known answer**: at `E = 2 kT ln 2` (`e^{-E/2kT} = 1/2`) the exact Schottky
   number for `N = 1` is `(1/2)/(1 - 1/2) = 1`, twice the dilute value `1/2`;
   the dilute formula is only asymptotic.
-/

namespace Coelestis.DefectsDiffusion.DiluteTest

open Coelestis.DefectsDiffusion Filter Topology

example : Tendsto (fun E => frenkelPairs 1 1 1 E / (Real.sqrt (1 * 1) * Real.exp (-E / (2 * 1))))
    atTop (𝓝 1) :=
  frenkelPairs_ratio_tendsto_one one_pos one_pos one_pos

example : Tendsto (fun E => schottkyPairs 1 1 E / (1 * Real.exp (-E / (2 * 1)))) atTop (𝓝 1) :=
  schottkyPairs_ratio_tendsto_one one_pos one_pos

theorem half_factor : Real.exp (-(2 * Real.log 2) / (2 * 1)) = 1 / 2 := by
  rw [show -(2 * Real.log 2) / (2 * 1) = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log two_pos]
  norm_num

example : schottkyPairs 1 1 (2 * Real.log 2) = 1 := by
  unfold schottkyPairs
  rw [half_factor]
  norm_num

example : schottkyPairs 1 1 (2 * Real.log 2) / (1 * Real.exp (-(2 * Real.log 2) / (2 * 1))) = 2 := by
  unfold schottkyPairs
  rw [half_factor]
  norm_num

end Coelestis.DefectsDiffusion.DiluteTest
