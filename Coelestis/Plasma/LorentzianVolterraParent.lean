import Coelestis.Plasma.LorentzianVolterraDecayAssembly

/-! PL-08 parent interface following the Volterra reduction to a damped oscillator.
The memory law and regularity remain explicit model assumptions. -/
set_option autoImplicit false
namespace Coelestis.Plasma

theorem lorentzian_volterra_parent
    (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r)) (t : ℝ) :
    E t = Real.exp (-a * t) * (C * Real.cos (ω * t)) ∧
      |E t| ≤ Real.exp (-a * t) * |C| :=
  lorentzian_response_eq_and_bound E a ω C hE hEq t

end Coelestis.Plasma
