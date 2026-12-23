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
  have hZeeman : HasDerivAt (fun b : ℝ => moment * b) moment 0 :=
    hasDerivAt_const_mul moment
  have hShiftPlus : HasDerivAt (fun b => chemicalPotential b + moment * b)
      (drift + moment) 0 := hFermi.fun_add hZeeman
  have hShiftMinus : HasDerivAt (fun b => chemicalPotential b - moment * b)
      (drift - moment) 0 := hFermi.fun_sub hZeeman
  have hStatePlus : HasDerivAt (fun b => states (chemicalPotential b + moment * b))
      (density / 2 * (drift + moment)) 0 := by
    exact hCount.comp_of_eq (x := 0) hShiftPlus (by simp only [mul_zero, add_zero])
  have hStateMinus : HasDerivAt (fun b => states (chemicalPotential b - moment * b))
      (density / 2 * (drift - moment)) 0 := by
    exact hCount.comp_of_eq (x := 0) hShiftMinus (by simp only [mul_zero, sub_zero])
  have hDifference := hStatePlus.fun_sub hStateMinus
  have hResponse := hDifference.const_mul moment
  have hScalar : moment * (density / 2 * (drift + moment) - density / 2 * (drift - moment)) =
      moment ^ 2 * density := by ring
  exact hResponse.congr_deriv hScalar

/-- Three-dimensional zero-temperature free gas, with one-spin count C E^(3/2). -/
theorem pauli_free_gas (μ : ℝ → ℝ) (C moment drift : ℝ)
    (hF : 0 < μ 0) (hμ : HasDerivAt μ drift 0) :
    let states := fun E : ℝ => C * E * Real.sqrt E
    HasDerivAt (fun b : ℝ => moment * (states (μ b + moment * b) - states (μ b - moment * b)))
      (moment ^ 2 * (3 * C * Real.sqrt (μ 0))) 0 := by
  intro states
  apply pauli_zeeman_susceptibility states μ moment _ drift _ hμ
  have hs := Real.sqrt_pos.mpr hF
  apply ((hasDerivAt_const_mul C (x := μ 0)).mul (Real.hasDerivAt_sqrt hF.ne')).congr_deriv
  field_simp
  nlinarith [congrArg (fun x => C * x) (Real.sq_sqrt hF.le)]

end Coelestis.MaterialsResponse
