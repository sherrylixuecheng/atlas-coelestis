import Coelestis.QuantumFieldTheory.ConstantScalarPCT

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open QFT MeasureTheory

-- Both sides hold for the same family and it is nonzero at arity two.
example : ∃ W : WightmanFamily Unit, WeakLocality 1 W ∧ WightmanPCT 1 trivialRep W ∧
    W 2 default ≠ 0 := by
  obtain ⟨W, _, _, _, _, hIff, hPCT, hNonzero⟩ := constant_scalar_pct_nonvacuous
  exact ⟨W, hIff.mpr hPCT, hPCT, hNonzero⟩

-- At arity zero, the integral is evaluation at the unique empty tuple.
example : ∃ W : WightmanFamily Unit, WightmanPCT 1 trivialRep W ∧
    ∀ f, W 0 default f = f default := by
  obtain ⟨W, hIntegral, _, _, _, _, hPCT, _⟩ := constant_scalar_pct_nonvacuous
  refine ⟨W, hPCT, fun f => ?_⟩
  rw [hIntegral 0 default f, Measure.volume_pi_eq_dirac default, integral_dirac]

end Coelestis.QuantumFieldTheory
