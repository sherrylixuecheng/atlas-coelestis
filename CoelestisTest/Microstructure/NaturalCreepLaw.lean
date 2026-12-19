import Coelestis.Microstructure.NaturalCreepLaw

/-!
# Tests for the natural creep law

1. **Non-vacuity**: one dislocation (`N = 1`) in a unit block (`h = W = 1`) has density `1`;
   with `α = μ = b = 1` the Taylor stress is `σ = 1`, and the glide path `x(t) = 2t` has the
   climb velocity `M σ = 2` (`M = 2`). The theorem then gives the shear rate `2`.
2. **Known answers**: `naturalCreepRate 1 1 1 2 1 = 2`; at `σ = 2` the rate is `16 = 2³ · 2`;
   Taylor inversion `ρ = σ²/(αμb)²` with `α = μ = 1`, `b = 2`, `ρ = 4` gives `σ = 4`.
-/

namespace Coelestis.Microstructure.Test

open Coelestis.Elasticity Coelestis.Microstructure

example : naturalCreepRate 1 1 1 2 1 = 2 := by norm_num [naturalCreepRate]

example : naturalCreepRate 1 1 1 2 2 = 16 := by norm_num [naturalCreepRate]

example : taylorStress 1 1 2 4 = 4 := by
  rw [taylorStress, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Joint witness for the block theorem. -/
example : HasDerivAt (fun s => plasticShear 1 1 1 (fun _ : Fin 1 => 2 * s))
    (naturalCreepRate 1 1 1 2 1) 0 := by
  refine hasDerivAt_plasticShear_naturalCreep (fun _ s => 2 * s) (fun _ _ => 2) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)) ?_ (fun _ => by norm_num)
  simp [taylorStress, lineDensity]

end Coelestis.Microstructure.Test
