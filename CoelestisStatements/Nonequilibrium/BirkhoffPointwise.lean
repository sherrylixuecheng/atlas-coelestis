import Mathlib

/-!
# NE-17 · Pointwise Birkhoff theorem for a real integrable observable

On a finite measure space, subtract the conditional expectation on the invariant
σ-algebra. For any positive drift penalty, the set where the penalized partial
sums are unbounded above is invariant. Mathlib's maximal ergodic inequality
restricted to that set forces it to be null. Apply this to both signs and
a countable family of penalties. No invertibility or ergodicity is needed.
-/

open MeasureTheory MeasurableSpace Filter
open scoped Topology
set_option autoImplicit false

namespace Coelestis.Nonequilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T : Ω → Ω} {g : Ω → ℝ}

/-- Almost surely, the time averages equal the invariant conditional expectation
in the limit, for every finite measure and every real integrable observable. -/
theorem birkhoff_pointwise_condExp (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop
      (𝓝 ((μ[g | invariants T]) x)) := by
  sorry

end Coelestis.Nonequilibrium
