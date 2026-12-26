import CoelestisStatements.CriticalPhenomena.YangLeeZerosMomentFree
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The inverse-root moment hypothesis in the Yang-Lee disk theorem (CP-37)

Theory: a zero-free disk gives an analytic limiting pressure when the normalized inverse-root
moments converge (CP-37.9).
Setting: one root per volume with unit weight; the root alternates between `2i` and `-2i`.
Proved: degree bound, zero exclusion and convergence of the real pressure on the whole real
segment all hold, while the finite-volume pressure has no limit at the point `i/2` of the disk.
Proof sketch: complex conjugate roots give the same modulus at real points; at `i/2` the two
moduli are `3/4` and `5/4`.
Not covered: necessity of the moment hypothesis for every root sequence (paper proof only).
Catalogue id: CP-37. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter Metric

open scoped Topology

/-- One root per volume, alternating between `2i` and `-2i`. -/
noncomputable def alternatingRoots (n : ℕ) : Fin 1 → ℂ := fun _ =>
  if Even n then 2 * Complex.I else -(2 * Complex.I)

/-- CP-37.9 fails without convergence of the inverse-root moments. -/
theorem yangLee_moment_hypothesis_counterexample :
    (∀ n : ℕ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) * ((1 : ℕ) : ℝ) ≤ 1) ∧
      (∀ n j, 1 ≤ ‖alternatingRoots n j‖) ∧
      (∀ x : ℝ, Tendsto
        (fun n => (1 : ℝ) * Real.log ‖yangLeePartition (alternatingRoots n) (x : ℂ)‖) atTop
        (𝓝 (Real.log ‖1 - (x : ℂ) / (2 * Complex.I)‖))) ∧
      Complex.I / 2 ∈ ball (0 : ℂ) 1 ∧
      ¬ ∃ p : ℝ, Tendsto
        (fun n => (1 : ℝ) * Real.log ‖yangLeePartition (alternatingRoots n) (Complex.I / 2)‖)
        atTop (𝓝 p) := by
  sorry

end Coelestis.CriticalPhenomena
