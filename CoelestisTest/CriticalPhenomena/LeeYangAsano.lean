import Coelestis.CriticalPhenomena.LeeYangAsano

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
