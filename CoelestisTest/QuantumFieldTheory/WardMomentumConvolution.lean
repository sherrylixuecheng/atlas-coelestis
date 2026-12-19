import Coelestis.QuantumFieldTheory.WardMomentumConvolution

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- A nonzero scalar inverse pair on a periodic group satisfies the full
convolution inverse premise. -/
example (f : ZMod 2 → ℂ) (x : ZMod 2) :
    wardPeriodicConvolution (fun r => if r = 0 then 2 else 0)
      (wardPeriodicConvolution (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) f) x = f x := by
  simp [wardPeriodicConvolution, ite_mul, Finset.sum_ite_eq', sub_zero] <;> norm_num

/-- The inverse symbol for a local propagator is nonzero. -/
example (p : AddChar (ZMod 2) ℂ) :
    wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) p = (2 : ℂ)⁻¹ := by
  simp [wardPeriodicSymbol, ite_mul, Finset.sum_ite_eq']

end Coelestis.QuantumFieldTheory
