import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SF-11 · Two-step steady turnover and the kinetic Sabatier optimum

An irreversible single-site cycle alternates between empty and occupied sites.
The positive pseudo-first-order constants are `kA` and `kB`. The stationary
site balance fixes the occupied fraction and the product flux. With Arrhenius
waiting times and two oppositely sloped linear barriers the flux has a unique
maximum fixed by the slope-weighted waiting times. Reversibility, site
interactions and the microscopic origin of the scaling relations are excluded.
-/
namespace Coelestis.Surface

/-- The unique steady occupied fraction and its turnover frequency. -/
theorem sabatier_steady_turnover {kA kB : ℝ} (hA : 0 < kA) (hB : 0 < kB) :
    (∃! θ : ℝ, 0 < θ ∧ θ < 1 ∧ kA * (1 - θ) = kB * θ) ∧
    (∀ θ : ℝ, kA * (1 - θ) = kB * θ →
      θ = kA / (kA + kB) ∧ kB * θ = 1 / (1 / kA + 1 / kB)) := by
  sorry

/-- The slow-step approximation gives an upper bound on the cycle flux and
overestimates it by at most a factor of two. -/
theorem sabatier_bottleneck_bounds {kA kB : ℝ} (hA : 0 < kA) (hB : 0 < kB) :
    min kA kB / 2 ≤ 1 / (1 / kA + 1 / kB) ∧
      1 / (1 / kA + 1 / kB) ≤ min kA kB := by
  sorry

/-- For positive scaled slopes and positive waiting-time coefficients the optimum
is at the logarithmic ratio imposing equality of the slope-weighted waiting times. -/
theorem sabatier_kinetic_optimum {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    let x₀ := Real.log (b * B / (a * A)) / (a + b)
    ∀ x : ℝ, x ≠ x₀ →
      1 / (A * Real.exp (a * x) + B * Real.exp (-b * x)) <
        1 / (A * Real.exp (a * x₀) + B * Real.exp (-b * x₀)) := by
  sorry

end Coelestis.Surface
