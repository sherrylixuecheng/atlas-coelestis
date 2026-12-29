import GibbsMeasure.Model.PlusPhase
import GibbsMeasure.Specification.Extremal
import GibbsMeasure.Mathlib.Probability.TailTriviality
import Mathlib.Tactic

/-!
# CP-36 · Pure-phase diagonal clustering for the square-lattice Ising plus state

The plus state for ferromagnetic coupling is the greatest Gibbs measure for the
stochastic order. In a proper convex decomposition, each component is dominated
by the plus state. Equality of the mixture on every increasing cylinder event
forces equality of the components, so the plus state is extreme.

Extremality gives tail triviality. The resulting uniform decorrelation of a fixed
event from events depending only on coordinates outside a large finite set applies
to the event that the diagonal spin is plus. Shift invariance gives a common
one-site mean. Writing the spin as twice its plus indicator minus one gives
clustering of the signed two-spin expectation to the square of this mean.
This supplies the clustering step for CP-36. The diagonal Toeplitz determinant
identification and its strong Szegő limit are separate steps.

References: Georgii, *Gibbs Measures and Phase Transitions*, (7.7) and (7.9).
-/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.GibbsMeasure Set
open scoped ENNReal Topology

namespace Coelestis.CriticalPhenomena

/-- The ferromagnetic Ising plus state is an extreme Gibbs measure on a countable,
locally finite graph. -/
theorem ising_plusState_mem_extremePoints {S : Type*} [Countable S]
    (graph : SimpleGraph S) [graph.LocallyFinite] (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    (plusState graph J h β : Measure (S → Bool)) ∈
      (G (isingSpecification graph J h β)).extremePoints ℝ≥0∞ := by
  sorry

/-- In the zero-field square-lattice Ising plus state, the expectation of the signed spin
product along the diagonal tends to the square of the signed one-site spin expectation. -/
theorem ising_plusState_diagonal_spin_clustering (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    let μ : Measure ((Fin 2 → ℤ) → Bool) := plusState (latticeGraph 2) J 0 β
    Tendsto (fun n : ℕ =>
      ∫ σ, spin (σ 0) * spin (σ (fun _ : Fin 2 => (n : ℤ))) ∂μ) atTop
      (𝓝 ((∫ σ, spin (σ 0) ∂μ) ^ 2)) := by
  sorry

end Coelestis.CriticalPhenomena
