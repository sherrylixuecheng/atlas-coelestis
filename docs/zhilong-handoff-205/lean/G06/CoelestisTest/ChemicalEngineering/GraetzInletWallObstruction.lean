import Coelestis.ChemicalEngineering.GraetzInletWallObstruction

/-!
Tests for `Coelestis.ChemicalEngineering.GraetzInletWallObstruction` (catalogue id CE-10).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering.Test

open Coelestis.ChemicalEngineering

/-- A uniform unit inlet is excluded. -/
example (q c : ℕ → ℝ) (hWall : ∀ i, graetzSeries (q i) 1 = 0) :
    ¬ HasSum (fun i => c i * graetzMode (q i) 1) 1 := fun h =>
  one_ne_zero (graetz_inlet_wall_value q c (fun _ => 1) hWall h)

/-- Non-vacuity of the uniform-convergence obstruction: `θ = 1 - r`, inlet `1`. -/
example : ¬ TendstoUniformlyOn (fun (_z : ℝ) (r : ℝ) => 1 - r) (fun _ => (1 : ℝ))
    (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc 0 1) :=
  (graetz_inlet_not_uniform (fun r _ => 1 - r) (fun _ => 1) (fun _ _ => by norm_num)
    one_ne_zero).2

end Coelestis.ChemicalEngineering.Test
