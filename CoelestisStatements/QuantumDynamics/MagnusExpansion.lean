import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Finite-matrix Magnus expansion: exact commuting solution and quadratic coefficient (QD-17)

For pairwise commuting continuous complex matrix generators on the real line, the
exponential of the integrated generator is the unique solution with initial value
one. The derivative follows by translating the commuting exponential to zero.
For arbitrary continuous generators, the second Dyson coefficient minus half the
square of the first is the second Magnus coefficient. The product rule and the
fundamental theorem of calculus split that square into the two time orderings.
The general noncommuting convergence bound of QD-11 requires further analysis.
-/

namespace Coelestis.QuantumDynamics

open scoped Matrix.Norms.Operator
open MeasureTheory NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear Magnus coefficient, also the first Dyson coefficient. -/
noncomputable def magnusFirst (A : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∫ s in 0..t, A s

/-- For pairwise commuting generators, the exponential of the first Magnus
coefficient solves the linear ODE globally, without a bound on integrated norm. -/
theorem magnusFirst_solves_of_commute (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A)
    (hComm : ∀ s t, Commute (A s) (A t)) :
    exp (magnusFirst A 0) = 1 ∧
      ∀ t, HasDerivAt (fun s => exp (magnusFirst A s))
        (A t * exp (magnusFirst A t)) t := by
  sorry

/-- Any solution of the commuting matrix initial-value problem is the exponential
of the integrated generator. -/
theorem magnusFirst_unique_of_commute (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A)
    (hComm : ∀ s t, Commute (A s) (A t)) (U : ℝ → Matrix ι ι ℂ) (hU₀ : U 0 = 1)
    (hU : ∀ t, HasDerivAt U (A t * U t) t) :
    U = fun t => exp (magnusFirst A t) := by
  sorry

/-- The quadratic Magnus coefficient is the second time-ordered Dyson coefficient
minus half the square of the first, for general continuous matrix generators. -/
theorem magnusSecond_eq_dysonSecond_sub (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (t : ℝ) :
    (1 / 2 : ℝ) • (∫ s in 0..t, A s * magnusFirst A s - magnusFirst A s * A s) =
      (∫ s in 0..t, A s * magnusFirst A s) - (1 / 2 : ℝ) • (magnusFirst A t ^ 2) := by
  sorry

end Coelestis.QuantumDynamics
