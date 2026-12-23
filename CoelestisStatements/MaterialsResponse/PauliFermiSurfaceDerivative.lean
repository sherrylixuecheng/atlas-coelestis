import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Pauli susceptibility from spin splitting (MR-19)

At zero temperature the two spin populations are primitive per-spin state
counts evaluated at Fermi cutoffs shifted by ±μ B. Allow an arbitrary
differentiable common chemical potential. Its first-order change cancels
from the spin population difference. The derivative of the count at the
zero-field cutoff is half the total density of states. The susceptibility
here is the derivative with respect to B.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Linear spin response is μ² times the total density of states. -/
theorem pauli_zeeman_susceptibility (states chemicalPotential : ℝ → ℝ)
    (moment density drift : ℝ)
    (hCount : HasDerivAt states (density / 2) (chemicalPotential 0))
    (hFermi : HasDerivAt chemicalPotential drift 0) :
    HasDerivAt (fun b : ℝ => moment *
      (states (chemicalPotential b + moment * b) -
        states (chemicalPotential b - moment * b))) (moment ^ 2 * density) 0 := by
  sorry

/-- Three-dimensional zero-temperature free gas, with one-spin count C E^(3/2). -/
theorem pauli_free_gas (μ : ℝ → ℝ) (C moment drift : ℝ)
    (hF : 0 < μ 0) (hμ : HasDerivAt μ drift 0) :
    let states := fun E : ℝ => C * E * Real.sqrt E
    HasDerivAt (fun b : ℝ => moment * (states (μ b + moment * b) - states (μ b - moment * b)))
      (moment ^ 2 * (3 * C * Real.sqrt (μ 0))) 0 := by
  sorry

end Coelestis.MaterialsResponse
