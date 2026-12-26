import CoelestisStatements.RateTheory.GroteHynes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# RT-11 (counterexample draft) · Which hypotheses of the Grote–Hynes root theorem are needed

**Theory and setting.** The Grote–Hynes frequency equation `λ = ω_b² / (λ + γ̂(λ))` with a real
function `γ̂` standing for the transformed friction, as in RT-11.1
(`groteHynesReactiveFrequency_existsUnique`).

**Results.**
* Monotonicity of `s γ̂(s)` is needed for uniqueness: `γ̂(s) = max 0 (3 − 3s)`, `ω_b = 1` is
continuous
  and nonnegative and has the two roots `1/2` and `1`.
* Continuity at `s = 0` is needed for existence: `γ̂(s) = 1/s`, the transform of the constant memory
  kernel `γ(t) = 1`, has a monotone product and no root for `ω_b = 1`.
* Nonnegativity is not needed: it follows on `s > 0` from monotonicity, because `s γ̂(s)` vanishes
  at `s = 0`.

**Scope.** The two-root function is a counterexample to a statement about real functions. It is not
the Laplace transform of a positive-definite memory kernel, for which `s γ̂(s)` is always monotone.
The constant kernel is positive definite and describes a static harmonic cage.

Catalogue id: RT-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Set

/-- Without monotonicity of `s γ̂(s)` the frequency equation can have two positive roots. -/
theorem groteHynes_two_roots_without_monotone :
    ∃ friction : ℝ → ℝ, (∀ s ≥ 0, 0 ≤ friction s) ∧
      ContinuousOn (fun s => s * friction s) (Ici 0) ∧
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ r₁ ≠ r₂ ∧
        r₁ = (1 : ℝ) ^ 2 / (r₁ + friction r₁) ∧ r₂ = (1 : ℝ) ^ 2 / (r₂ + friction r₂) := by
  sorry

/-- Without continuity of `s γ̂(s)` at `s = 0` there can be no positive root. The witness
`γ̂(s) = 1/s` is the Laplace transform of the constant memory kernel `γ(t) = 1`. -/
theorem groteHynes_no_root_constant_memory :
    ∃ friction : ℝ → ℝ, (∀ s ≥ 0, 0 ≤ friction s) ∧
      MonotoneOn (fun s => s * friction s) (Ici 0) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ r = (1 : ℝ) ^ 2 / (r + friction r) := by
  sorry

/-- Nonnegativity of the friction at positive arguments follows from monotonicity. -/
theorem groteHynes_friction_nonneg_of_monotone (friction : ℝ → ℝ)
    (hMonotone : MonotoneOn (fun s => s * friction s) (Ici 0)) (s : ℝ) (hs : 0 < s) :
    0 ≤ friction s := by
  sorry

/-- The unique-root theorem without the nonnegativity hypothesis. -/
theorem groteHynes_existsUnique_of_monotone (ωBarrier : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier)
    (hContinuous : ContinuousOn (fun s => s * friction s) (Ici 0))
    (hMonotone : MonotoneOn (fun s => s * friction s) (Ici 0)) :
    ∃! reactive : ℝ, 0 < reactive ∧
      reactive = ωBarrier ^ 2 / (reactive + friction reactive) := by
  sorry

end Coelestis.RateTheory
