import QFT.Wightman.BHW.SpinStatistics
import Coelestis.AdvancedQuantum.ConstantScalarWightman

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
  obtain ⟨_, W, hIntegral, hSpectrum, hCovariance, _, _, hLocality, hNonzero⟩ :=
    Coelestis.AdvancedQuantum.constant_scalar_wightman_nonvacuous
  have hZero : ZeroMomentumSpectrumCondition W := by
    intro n α f hf
    simpa [hIntegral, minkowskiFourier, minkowskiInner_zero_left] using hf
  have hIff : WeakLocality 1 W ↔ WightmanPCT 1 trivialRep W :=
    ⟨wightman_pct_of_spectrumCondition trivialRep W hSpectrum hCovariance,
      weakLocality_of_wightman_pct trivialRep W hZero hCovariance⟩
  exact ⟨W, hIntegral, hSpectrum, hZero, hCovariance, hIff, hIff.mp hLocality, hNonzero⟩

end Coelestis.QuantumFieldTheory
