import Coelestis.AMOPhysics.StarkDipoleElement

/-!
# Tests for the hydrogen dipole matrix element (AM-04)

* Known answers: `Y₀₀ = 1/(2√π)`; `R₂₁(0) = 0` (the `p` function vanishes at the nucleus) and
  `R₂₀(2a₀) = 0` (the radial node of `2s`); `Y₁₀(π/2) = 0`.
* Non-vacuity: `a₀ = 1` satisfies `0 < a₀`, and then `⟨2s|z|2p₀⟩ = −3`.
-/

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics

/-- Known answer: the radial node of `2s` sits at `r = 2a₀`. -/
example (a : ℝ) (ha : a ≠ 0) : hydrogenR20 a (2 * a) = 0 := by
  simp [hydrogenR20, ha]

/-- Known answer: `R₂₁` vanishes at the nucleus. -/
example (a : ℝ) : hydrogenR21 a 0 = 0 := by
  simp [hydrogenR21]

/-- Known answer: `Y₁₀` vanishes on the equator. -/
example : hydrogenY10 (Real.pi / 2) = 0 := by
  simp [hydrogenY10, Real.cos_pi_div_two]

/-- Non-vacuity witness: at `a₀ = 1` the matrix element is `−3`. -/
example : hydrogenDipole2s2p0 1 = -3 := by
  simpa using hydrogenDipole2s2p0_eq (a := 1) one_pos

end Coelestis.AMOPhysics.Test
