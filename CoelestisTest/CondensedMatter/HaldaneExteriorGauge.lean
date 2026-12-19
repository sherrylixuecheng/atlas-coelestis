import Coelestis.CondensedMatter.HaldaneExteriorGauge

/-! # CD-14 · Both exterior mass signs give nonzero occupied sections -/

open Coelestis.CondensedMatter

example (k : ℝ × ℝ) : haldaneExteriorGauge 6 1 k ≠ 0 :=
  ((haldane_exterior_global_gauge 6 1 (by norm_num)).1 k).1

example (k : ℝ × ℝ) : haldaneExteriorGauge (-6) 1 k ≠ 0 :=
  ((haldane_exterior_global_gauge (-6) 1 (by norm_num)).1 k).1
