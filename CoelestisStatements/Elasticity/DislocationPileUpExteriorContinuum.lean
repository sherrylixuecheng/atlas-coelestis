import CoelestisStatements.Elasticity.DislocationPileUpExteriorStress
import CoelestisStatements.Elasticity.DislocationPileUpWeakContinuum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# EA-13 · Exterior stress in the continuum limit of an equilibrated pile-up

At distance `A N s / (2 τ)` ahead of a pinned leader with `N` mobile
dislocations, the resolved shear relative to the applied shear converges to
`√(1 + 4 / s)` at every fixed `s > 0`. Separating the pin gives a finite
correction `2 / (N s)`. The mobile sum converges by the bounded continuous
test theorem, and a rational substitution evaluates the continuum integral.
This is a fixed-scaled-distance limit on the original slip line.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The normalized continuum density applied to the reciprocal exterior kernel. -/
theorem pileUp_continuum_exterior_kernel (s : ℝ) (hs : 0 < s) :
    pileUpContinuumTest (fun u => (s + max u 0)⁻¹) =
      (Real.sqrt (1 + 4 / s) - 1) / 2 := by
  sorry

/-- Finite resolved shear at the scaled exterior probe, with the pin separated. -/
theorem discretePileUp_exterior_scaled_eq {n : ℕ} (x : Fin (n + 2) → ℝ)
    (A τ s : ℝ) (hA : 0 < A) (hτ : 0 < τ) (hs : 0 < s) (hx : StrictMono x) :
    discretePileUpExteriorStress x A τ (A * ((n : ℝ) + 1) * s / (2 * τ)) / τ =
      1 + 2 / (((n : ℝ) + 1) * s) +
        2 * pileUpEmpiricalTest x A τ (fun u => (s + max u 0)⁻¹) := by
  sorry

/-- The actual equilibrated discrete exterior stress has the square-root continuum profile. -/
theorem discretePileUp_exterior_stress_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ s : ℝ) (hA : 0 < A) (hτ : 0 < τ) (hs : 0 < s)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0) :
    Tendsto (fun n => discretePileUpExteriorStress (x n) A τ
      (A * ((n : ℝ) + 1) * s / (2 * τ)) / τ) atTop (𝓝 (Real.sqrt (1 + 4 / s))) := by
  sorry

end Coelestis.Elasticity
