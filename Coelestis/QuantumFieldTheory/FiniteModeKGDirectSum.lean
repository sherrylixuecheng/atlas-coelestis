import Coelestis.QuantumFieldTheory.FiniteModeKGOperator
import Coelestis.QuantumFieldTheory.FiniteModeCCRAssembly

/-!
# QF-01 · spectral direct sum of finite Klein–Gordon modes

Different frequencies do not solve one common Klein–Gordon operator.  The
finite spectral truncation therefore carries a family of modewise operators.
This file records the direct-sum equation and its causal kernel separately,
without identifying the family with the continuum propagator.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

structure FiniteKGFamily (n : ℕ) where
  modes : Fin n → DiscreteKGMode
  weights : Fin n → ℝ

def familyKernel {n : ℕ} (F : FiniteKGFamily n) (t s : ℤ) : ℝ :=
  finiteKGOperatorKernel F.modes F.weights t s

/-- Every spectral component satisfies its own Klein–Gordon equation. -/
theorem family_component_solves {n : ℕ} (F : FiniteKGFamily n)
    (i : Fin n) (t s : ℤ) :
    discreteKG (F.modes i).omega (fun r => (F.modes i).value (r - s)) t = 0 := by
  simpa [discreteKG, sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc,
    sub_eq_add_neg] using (F.modes i).equation (t - s)

/-- The weighted direct sum is a finite superposition of modewise solutions. -/
theorem family_kernel_is_weighted_direct_sum {n : ℕ} (F : FiniteKGFamily n)
    (t s : ℤ) :
    familyKernel F t s = ∑ i, F.weights i * (F.modes i).value (t - s) := by
  rfl

/-- Odd modes give antisymmetry of the complete finite spectral kernel. -/
theorem family_kernel_antisymm {n : ℕ} (F : FiniteKGFamily n)
    (hodd : ∀ i r, (F.modes i).value (-r) = -(F.modes i).value r)
    (t s : ℤ) :
    familyKernel F s t = - familyKernel F t s := by
  exact finiteKGOperatorKernel_antisymm F.modes F.weights t s hodd

end Coelestis.QuantumFieldTheory
