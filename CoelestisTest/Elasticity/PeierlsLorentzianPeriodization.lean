import Coelestis.Elasticity.PeierlsLorentzianPeriodization

/-! # Nonzero core width and its centered continuum density. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example : pnLorentzianSlope 1 0 = (Real.pi⁻¹ : ℝ) := by
  simp [pnLorentzianSlope, one_div]

example : (∑' n : ℤ, pnLorentzianSlope 1 ((1 / 2 : ℝ) + n)) =
    ∑' n : ℤ, (Real.exp (-(2 * Real.pi * 1) * |(n : ℝ)|) : ℂ) *
      AddCircle.fourier n ((1 / 2 : ℝ) : UnitAddCircle) :=
  pn_lorentzian_periodization 1 (by norm_num) (1 / 2)

end Coelestis.Elasticity
