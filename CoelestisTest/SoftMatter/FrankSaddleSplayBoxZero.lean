import Coelestis.SoftMatter.FrankSaddleSplayBoxZero

/-! PS-74 · Witness for zero-gradient saddle-splay box flux (part of PS-15). -/

set_option autoImplicit false
open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

example :
    (∫ x in Icc (0 : Fin 3 → ℝ) 1,
      frankSaddleDensity ((fun _ => 0) x)) = 0 := by
  have h := frank_saddleSplay_box_flux_zero
    (0 : Fin 3 → ℝ) 1 (by norm_num) (Pi.single 2 1)
  simpa [frankSaddleSplayCurrent, frankSaddleDensity] using h

end Coelestis.SoftMatter
