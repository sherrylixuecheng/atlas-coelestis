import Coelestis.SolidElectronic.ConnectedZoneFilling

/-!
A flat band on the unit interval satisfies the hypotheses; the two-point grid of the BS-04 tests
is not preconnected.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic

/-- A constant band below the level is separated. -/
example : (∀ k : unitInterval, (fun _ => (0 : ℝ)) k < 1) ∨
    (∀ k : unitInterval, 1 < (fun _ => (0 : ℝ)) k) :=
  band_separated_of_avoids continuous_const (fun _ => zero_ne_one)

/-- On a two-point grid an unoccupied level need not separate the band. -/
example : ¬ ((∀ k : Fin 2, (k : ℝ) < 1 / 2) ∨ (∀ k : Fin 2, (1 / 2 : ℝ) < k)) := by
  rintro (h | h)
  · have := h 1
    norm_num at this
  · have := h 0
    norm_num at this

end Coelestis.SolidElectronic.Test
