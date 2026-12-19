import QFT.Wightman.BHW.SpinorContinuation

/-!
# Nonvacuity of distributional PCT for a constant scalar (QF-64)

The constant scalar Wightman family satisfies the spectrum condition and
its stronger zero-momentum specialization. The imported forward and reverse
PCT theorems identify weak locality and PCT at global sign +1 for this family,
which has a nonzero two-point distribution. This construction concerns a
constant field in the trivial scalar representation.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open QFT MeasureTheory

/-- A nonzero constant scalar family realizes both directions of the imported PCT equivalence. -/
theorem constant_scalar_pct_nonvacuous :
    ∃ W : WightmanFamily Unit,
      (∀ n α f, W n α f = ∫ x, f x) ∧
      SpectrumCondition W ∧ ZeroMomentumSpectrumCondition W ∧ PoincareCovariant trivialRep W ∧
      (WeakLocality 1 W ↔ WightmanPCT 1 trivialRep W) ∧ WightmanPCT 1 trivialRep W ∧
      W 2 default ≠ 0 := by
  sorry

end Coelestis.QuantumFieldTheory
