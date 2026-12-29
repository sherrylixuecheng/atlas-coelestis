import Coelestis.CondensedMatter.GLCriticalSuperconductingTail

/-!
# CD-20 · A finite endpoint-potential bound and an actual tail witness

At order parameter one half the potential lies between one half and
three quarters. The existing whole-line profile realizes the positive
critical hypotheses and hence the stated logarithmic rate at its
superconducting end.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.CondensedMatter

open Coelestis.CondensedMatter

example : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 - 1 - 2 * Real.log (1 / 2) ∧
    (1 / 2 : ℝ) ^ 2 - 1 - 2 * Real.log (1 / 2) ≤ 3 / 4 := by
  norm_num at ⊢
  have h := gl_critical_superconducting_potential_bounds (1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : ∃ f A : ℝ → ℝ, glPositiveCriticalProfile f A ∧
    Tendsto (fun x => deriv (fun t => Real.log (1 - f t)) x) atBot (𝓝 1) := by
  obtain ⟨f, A, hRange, hF, hA, hFL, _, hAL, _, _⟩ := gl_critical_whole_line
  have hProfile : glPositiveCriticalProfile f A := ⟨hRange, hF, hA, hFL, hAL⟩
  exact ⟨f, A, hProfile, (gl_critical_superconducting_tail_limits f A hProfile).2.2⟩

end CoelestisTest.CondensedMatter
