import Coelestis.AdvancedQuantum.ConstantScalarWightman

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT MeasureTheory

example : ∃ (W : WightmanFamily Unit), W 2 default ≠ 0 := by
  obtain ⟨_, W, _, _, _, _, _, _, h⟩ := constant_scalar_wightman_nonvacuous
  exact ⟨W, h⟩

-- At arity zero there is one spacetime tuple and its volume is one.
example : ∃ W : WightmanFamily Unit, W 2 default ≠ 0 ∧
    ∀ f, W 0 default f = f default := by
  obtain ⟨_, W, hIntegral, _, _, _, _, _, hNonzero⟩ := constant_scalar_wightman_nonvacuous
  refine ⟨W, hNonzero, fun f => ?_⟩
  rw [hIntegral 0 default f, Measure.volume_pi_eq_dirac default, integral_dirac]

end Coelestis.AdvancedQuantum
