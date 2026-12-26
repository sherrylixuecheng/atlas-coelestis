import Coelestis.Plasma.FreeStreamingRegularity

/-!
# PL-16 · Tests

The decay bound is applied to an exponential profile and the negative result to indices `1/2 < 1`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

/-- An exponential profile satisfies the Gevrey hypothesis with index one. -/
example (t : ℝ) :
    ‖freeDensityMode (fun _ η => ((Real.exp (-|η|) : ℝ) : ℂ)) 1 t‖ ≤
      1 * Real.exp (-1 * |1 * t| ^ (1 : ℝ)) := by
  apply freeDensityMode_decay
  intro η
  simp [Complex.norm_real, abs_of_pos (Real.exp_pos _)]

/-- Square-root regularity does not give exponential decay. -/
example : ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ‖freeDensityMode (fun _ η => ((Real.exp (-|η| ^ (1 / 2 : ℝ)) : ℝ) : ℂ)) 1 t‖ ≤
      C * Real.exp (-1 * t ^ (1 : ℝ)) :=
  freeDensityMode_no_faster_decay (by norm_num) (by norm_num) one_pos

/-- Known answer: the mode is the profile at `k t`. -/
example : freeDensityMode (fun k η => ((k + η : ℝ) : ℂ)) 2 3 = 8 := by
  norm_num [freeDensityMode]

end CoelestisTest.Plasma
