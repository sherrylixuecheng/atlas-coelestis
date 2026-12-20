import Coelestis.QuantumFieldTheory.FiniteModeKGOperator
import Coelestis.QuantumFieldTheory.FiniteModeCCRAssembly

/-!
# QF-01 · finite-mode KG to CCR bridge

The finite sine-mode kernel is simultaneously a solution of the discrete
Klein--Gordon equation and an antisymmetric CCR kernel.  This is the source and
Green-identity layer used before a continuum propagator is constructed.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Applying the discrete Klein--Gordon operator to the finite mode kernel is
exactly the weighted sum of the mode equations when all modes share one frequency. -/
theorem finiteKGOperatorKernel_operator_identity {n : ℕ}
    (ω : ℝ) (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ)
    (hω : ∀ i, (m i).omega = ω) (t s : ℤ) :
    discreteKG ω (fun r => finiteKGOperatorKernel m w r s) t =
      ∑ i, w i * discreteKG (m i).omega (fun r => (m i).value (r - s)) t := by
  classical
  simp only [discreteKG, finiteKGOperatorKernel]
  simp_rw [Finset.sum_apply]
  simp_rw [← hω]
  ring

/-- Every finite weighted mode kernel solves the discrete KG equation in the
left time variable when all component modes share a frequency and satisfy their recurrence. -/
theorem finiteKGOperatorKernel_solves_left_zero {n : ℕ}
    (ω : ℝ) (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ)
    (hω : ∀ i, (m i).omega = ω) (t s : ℤ) :
    discreteKG ω (fun r => finiteKGOperatorKernel m w r s) t = 0 := by
  rw [finiteKGOperatorKernel_operator_identity ω m w hω]
  exact finiteKGOperatorKernel_solves_left m w t s

/-- The equal-time CCR kernel vanishes for odd sine modes. -/
theorem finiteKGOperatorKernel_equal_time_of_odd {n : ℕ}
    (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ)
    (hodd : ∀ i r, (m i).value (-r) = -(m i).value r) (t : ℤ) :
    finiteKGOperatorKernel m w t t = 0 := by
  classical
  unfold finiteKGOperatorKernel
  simp only [sub_self, hodd, neg_zero, mul_zero, Finset.sum_const_zero]

end Coelestis.QuantumFieldTheory
