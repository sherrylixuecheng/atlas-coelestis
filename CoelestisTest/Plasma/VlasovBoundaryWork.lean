import Coelestis.Plasma.VlasovBoundaryWork

/-!
# Tests for the velocity-boundary flux (PL-37)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Plasma.Test

/-- Known answer: unit distribution and unit field on `[0, 1]` lose energy flux `1/2`. -/
example : velocityBoundaryFlux (fun _ _ => 1) (fun _ => 1) 0 1 = 1 / 2 := by
  norm_num [velocityBoundaryFlux]

/-- A symmetric interval has no net flux for an even distribution. -/
example : velocityBoundaryFlux (fun _ v => v ^ 2) (fun _ => 1) (-1) 1 = 0 := by
  norm_num [velocityBoundaryFlux]

end Coelestis.Plasma.Test
