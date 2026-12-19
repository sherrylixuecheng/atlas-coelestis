import Coelestis.SolidElectronic.WannierStripDecay

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- The constant unit orbital supplies a nonzero periodic holomorphic gauge. -/
example (n : ℤ) :
    ‖wannierStripCoeff (fun _ => 1) n‖ ≤ 1 * Real.exp (-1 * |(n : ℝ)|) :=
  norm_wannierStripCoeff_le (fun _ => 1) (by norm_num) (fun _ => rfl)
    (differentiableOn_const 1) (fun _ _ _ => by simp) n

/-- The zero-cell coefficient of the constant unit orbital is one. -/
example : wannierStripCoeff (fun _ => 1) 0 = 1 := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp [wannierStripCoeff, hp]

end Coelestis.SolidElectronic
