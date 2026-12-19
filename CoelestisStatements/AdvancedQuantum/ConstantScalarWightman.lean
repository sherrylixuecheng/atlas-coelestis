import QFT.Wightman.Framework.Axioms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# A constant scalar Wightman model (QA-38)

The trivial scalar representation carries the unit constant field.
At every arity, its Wightman distribution integrates the test function.
The model is supported at zero momentum, is invariant under the
diagonal Poincaré action and reversal, and has positivity because
the Wightman quadratic form is the squared modulus of one scalar.
A nonzero two-point distribution witnesses consistency of these hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT MeasureTheory

/-- The scalar representation admits a nonzero constant Wightman family satisfying the spin-statistics hypotheses. -/
theorem constant_scalar_wightman_nonvacuous :
    ∃ (S : StarStructure trivialRep) (W : WightmanFamily Unit),
      (∀ n α f, W n α f = ∫ x, f x) ∧
      SpectrumCondition W ∧ PoincareCovariant trivialRep W ∧ Positivity S W ∧
      trivialRep.HasSpinParity 1 ∧ WeakLocality 1 W ∧ W 2 default ≠ 0 := by
  sorry

end Coelestis.AdvancedQuantum
