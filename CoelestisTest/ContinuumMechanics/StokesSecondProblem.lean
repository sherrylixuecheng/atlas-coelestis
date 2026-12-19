import Coelestis.ContinuumMechanics.StokesSecondProblem

/-!
# Tests for Stokes' second problem

* Known answers: `ω = 2`, `ν = 1` give `k = √(2/2) = 1`; the plate velocity at `t = 0` is `U`.
* Non-vacuity: the theorem applies at `ω = 2`, `ν = 1`, giving the diffusion equation and the
  decay of the unit-amplitude layer.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Filter Topology

example : stokesWavenumber 2 1 = 1 := by
  unfold stokesWavenumber; norm_num

example : stokesLayer 3 2 1 0 0 = 3 := by
  simp [stokesLayer]

/-- Non-vacuity witness: the hypotheses hold for `ω = 2`, `ν = 1`. -/
example : Tendsto (fun y => stokesLayer 1 2 1 y 0) atTop (𝓝 0) :=
  (stokes_second_problem (U := 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)).2.2.2 0

example (y t : ℝ) : deriv (fun s => stokesLayer 1 2 1 y s) t =
    1 * deriv (fun z => deriv (fun z' => stokesLayer 1 2 1 z' t) z) y :=
  (stokes_second_problem (U := 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)).1 y t

end Coelestis.ContinuumMechanics
