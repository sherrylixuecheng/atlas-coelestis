import CoelestisStatements.Plasma.LorentzianVolterraDecayAssembly
set_option autoImplicit false
namespace Coelestis.Plasma

/-- Conditional Landau damping envelope after the Lorentzian Volterra
    reduction. General kinetic reduction is intentionally not asserted here. -/
theorem landau_damping_bound_of_lorentzian_volterra
    (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E)
    (ha : 0 < a)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r))
    {t : ℝ} (ht : 0 ≤ t) :
    |E t| ≤ Real.exp (-a * t) * |C| := by
  have h := (lorentzian_response_eq_and_bound E a ω C hE hEq t).2
  exact h

end Coelestis.Plasma
