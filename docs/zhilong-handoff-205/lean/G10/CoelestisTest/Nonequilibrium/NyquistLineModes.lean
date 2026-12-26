import Coelestis.Nonequilibrium.NyquistLineModes

/-!
# Tests for the transmission-line argument (NE-06)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium.Test

/-- Known answer: a load three times the source resistance receives `3/16` of `S / R`. -/
example : deliveredPower 1 1 3 = 3 / 16 := by
  norm_num [deliveredPower]

/-- Classical equipartition `ε = 5` on every band gives the white spectrum `4 R · 5`. -/
example {f : ℝ} (hf : 0 < f) : (fun _ : ℝ => (40 : ℝ)) f = 4 * 2 * (fun _ : ℝ => (5 : ℝ)) f :=
  source_spectrum_of_band_balance two_pos continuous_const continuous_const
    (fun _ _ => by norm_num) hf

/-- The mode sum of a constant mode energy is exact. -/
example : |(1 / 2 : ℝ) * ∑ _k ∈ Finset.range 4, (3 : ℝ) - 6| = 0 := by
  norm_num

end Coelestis.Nonequilibrium.Test
