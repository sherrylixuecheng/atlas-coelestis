import Coelestis.SolidState.GraphVersusMetricSymmetry

/-!
The exchange preserves bonds but is not an isometry of the `1 : 2` rectangle.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState
open Matrix

example : IsSquareBond ![1, 0] := by norm_num [IsSquareBond]

example : ¬ axisExchangeᵀ * rectangularGram 2 * axisExchange = rectangularGram 2 := by
  rw [axisExchange_isometry_iff]
  norm_num

/-- The identity is among the four rectangular isometries. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * rectangularGram 2 * 1 = rectangularGram 2 :=
  (rectangular_isometry_iff le_rfl 1).mpr (by simp)

end Coelestis.SolidState.Test
