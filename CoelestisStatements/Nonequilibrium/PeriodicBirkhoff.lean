import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# NE-36 · Birkhoff averages on a periodic orbit

For any map and any real observable, the averages along a periodic orbit converge to the
average over one period. The proof writes each Birkhoff sum as a whole number of periods
and a remainder of bounded length. This includes the pointwise convergence claim for
finite permutations. NE-36.2 (below) is Birkhoff's pointwise ergodic theorem for invertible
measure-preserving maps of a finite measure space; non-invertible maps are not covered.
-/

namespace Coelestis.Nonequilibrium

open Filter Finset Function
open scoped Topology

set_option autoImplicit false

theorem periodic_birkhoff_average {α : Type*} (f : α → α) (g : α → ℝ)
    (x : α) (p : ℕ) (hp : 0 < p) (hPeriod : f^[p] x = x) :
    Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop
      (𝓝 (birkhoffAverage ℝ f g p x)) := by
  sorry

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## NE-36.2 · Birkhoff's pointwise ergodic theorem for invertible maps

Version: `T : Ω ≃ᵐ Ω` a measurable bijection with measurable inverse that preserves a finite measure
`μ`, and `g` integrable. For `μ`-a.e. `ω` the averages `(1/n) ∑_{k<n} g (Tᵏ ω)` converge to the
conditional expectation of `g` on the σ-algebra of `T`-invariant measurable sets
(`MeasurableSpace.invariants T`). Not covered: non-invertible measure-preserving maps and σ-finite
infinite measures.
-/

section Invertible

open MeasureTheory

universe u

/-- **NE-36.2 · Birkhoff's pointwise ergodic theorem (invertible maps).** For a measurable
bijection `T` with measurable inverse preserving a finite measure `μ` and an integrable
`g : Ω → ℝ`, for `μ`-a.e. `ω` the Birkhoff averages `(1/n) ∑_{k<n} g (Tᵏ ω)` converge to
`μ[g | invariants T] ω`, the conditional expectation on the `T`-invariant σ-algebra. -/
theorem birkhoff_ergodic_invertible {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) {g : Ω → ℝ}
    (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n ω) atTop
      (𝓝 ((μ[g | MeasurableSpace.invariants T]) ω)) := by
  sorry

end Invertible

end Coelestis.Nonequilibrium
