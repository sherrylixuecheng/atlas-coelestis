import Coelestis.CriticalPhenomena.LeeYangAsano
import Coelestis.CriticalPhenomena.LeeYangCoefficientContraction

open Coelestis.CriticalPhenomena

example (z : ℂ) (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  have hlin (u : ℂ) (hu : ‖u‖ < 1) : 1 + u ≠ 0 := by
    intro h
    have he : u = -1 := by linear_combination h
    simpa [he] using hu
  have h := leeYang_asano_contract 1 1 1 1 (by
    intro u v hu hv
    convert mul_ne_zero (hlin u hu) (hlin v hv) using 1
    ring) z hz
  simpa using h

namespace LYTest
open Coelestis.CriticalPhenomena

-- Asano contraction of the ferromagnetic edge 1 + a z + (a + z) w with a = 1/2.
example (z : ℂ) (hz : ‖z‖ < 1) : (1 : ℂ) + 1 * z ≠ 0 :=
  leeYang_asano_contract 1 ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) 1 (fun x y hx hy => by
    rw [one_mul]
    exact leeYang_ferromagnetic_edge_stable (1 / 2) (by norm_num) (by norm_num) x y hx hy) z hz

end LYTest
